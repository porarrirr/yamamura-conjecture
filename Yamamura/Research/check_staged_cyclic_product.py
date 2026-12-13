#!/usr/bin/env python3
"""Lazy tensor-record products with resumable cyclic blocks, value and first jet."""
from argparse import ArgumentParser
from hashlib import file_digest
import json
from math import gcd
from pathlib import Path
from random import Random
import resource
from struct import pack, unpack
from tempfile import TemporaryDirectory
from time import monotonic

from flint import fmpz_poly as Z
from check_packet_collision_ledger import helper

class IndexedRecord:
    def __init__(self, path):
        self.file=path.open('rb')
        f=self.file
        self.d,c=unpack('<II',f.read(8))
        self.fields=[];self.ranges=[]
        for _ in range(c):
            start=f.tell(); n,=unpack('<I',f.read(4))
            offsets=[]
            for _ in range(n):
                length,=unpack('<I',f.read(4))
                assert length>0
                offset=f.tell()
                offsets.append((offset,length)); f.seek(length,1)
            self.fields.append(offsets)
            self.ranges.append((start,f.tell()-start))
        assert f.tell()==path.stat().st_size

    def block(self, component, i, end, inverse):
        f=self.file; field=self.fields[component]; d=self.d
        a=[]
        for k in range(i,end):
            j=k*inverse%d
            if j>=len(field):
                a.append(0)
            else:
                position,n=field[j];f.seek(position)
                a.append(int.from_bytes(f.read(n),'little',signed=True))
        return Z(a)

    def copy_first(self,out):
        f=self.file;pos,n=self.ranges[0];f.seek(pos)
        while n:
            b=f.read(min(n,1<<20));assert b
            out.write(b);n-=len(b)

def digest(p):
    with p.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()

class PairInput:
    def __init__(self,path):
        if path.suffix != '.json':
            base=IndexedRecord(path)
            assert len(base.fields)==2
            self.refs=[(base,0),(base,1)]
        else:
            a=json.loads(path.read_text())
            assert a['format']=='tensor-components-1' and len(a['components'])==2
            self.refs=[]
            for r in a['components']:
                member=(path.parent/r['path']).resolve()
                assert member.is_relative_to(path.parent.resolve())
                assert digest(member)==r['sha256']
                value=IndexedRecord(member)
                assert value.d==a['conductor'] and value.fields
                self.refs.append((value,0))
        self.d=self.refs[0][0].d
        assert all(x.d==self.d and len(x.fields[k])<=self.d for x,k in self.refs)

    def block(self, component, i, end, inverse):
        value, k=self.refs[component]
        return value.block(k,i,end,inverse)

def make_context(left,right,u,width,parts):
    parts.mkdir(parents=True,exist_ok=True)
    want={"left":digest(left),"right":digest(right),"right_exponent":u,
          "block_width":width,"format":1}
    spec=parts/'source.json'
    if spec.exists():assert json.loads(spec.read_text())==want
    else:
        assert not any(parts.iterdir()),"restore checkpoints with their original source manifest"
        temp=spec.with_suffix('.tmp');temp.write_text(json.dumps(want,sort_keys=True))
        temp.replace(spec)

def compute(mod,left,right,u,width,parts,result,checkpoint_every=4,limit=None):
    """No eager loading of the input polynomials or their conjugates."""
    assert width>0 and checkpoint_every>0 and (limit is None or limit>=0)
    make_context(left,right,u,width,parts)
    A,B=PairInput(left),PairInput(right);d=A.d
    assert B.d==d and gcd(u,d)==1
    inv=pow(u,-1,d) if d>1 else 0
    R=mod.tensor(d); offsets=list(range(0,d,width))

    def run(tag,channels):
        ops=[(r,s,i,j) for r,s in channels for i in offsets for j in offsets]
        state=parts/(tag+'.tensor'); k=0;V=Z([0])
        if state.exists():
            e,z=mod.read_record(state);assert e==d and len(z)==2 and z[1].degree()<=0
            V,k=z[0],int(z[1][0]);assert 0<=k<=len(ops)
        end=min(len(ops),k+limit) if limit is not None else len(ops)
        clock=monotonic()
        for l in range(k,end):
            r,s,i,j=ops[l]
            a=A.block(r,i,min(i+width,d),1)
            b=B.block(s,j,min(j+width,d),inv)
            if not(a.is_zero() or b.is_zero()):
                V+=R.reduce(mod.rotate(a*b,i+j,d))
            if (l+1)%checkpoint_every==0 or l+1==end:
                mod.write_record(state,d,(V,Z([l+1])))
                print(tag,l+1,len(ops),round(monotonic()-clock,3),
                      resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        return state if end==len(ops) else None

    W=run('value',[(0,0)])
    if W is None:return False
    J=run('jet',[(0,1),(1,0)])
    if J is None:return False
    out=result.with_suffix('.stage')
    if result.suffix=='.json':
        # Expose the two immutable component records without a second giant copy.
        target=result.parent.resolve()
        members=[x.resolve() for x in (W,J)]
        assert all(x.is_relative_to(target) for x in members)
        out.write_text(json.dumps({"format":"tensor-components-1","conductor":d,
            "components":[{"path":str(x.relative_to(target)),"sha256":digest(x)}
                          for x in members]},sort_keys=True))
    else:
        with out.open('wb') as f:
            f.write(pack('<II',d,2))
            for x in (W,J):IndexedRecord(x).copy_first(f)
    out.replace(result)
    return True

def controls(mod):
    r=Random(53361)
    for d,u in ((9,4),(21,2),(25,6),(49,8),(77,2),(121,12)):
        R=mod.tensor(d)
        for cap in (3,11):
            with TemporaryDirectory() as tmp:
                p=Path(tmp);l=p/'L.tensor';s=p/'R.tensor';out=p/'out.tensor'
                A,B=[tuple(R.reduce(Z([r.randrange(-255,256) for _ in range(d)])) for _ in range(2))
                     for _ in (0,1)]
                mod.write_record(l,d,A);mod.write_record(s,d,B)
                assert not compute(mod,l,s,u,cap,p/'parts',out,limit=1)
                assert not out.exists()
                assert compute(mod,l,s,u,cap,p/'parts',out)
                assert mod.read_record(out)==(d,R.mul(A,R.conjugate(B,u)))
    # A component manifest can be consumed directly, without a concatenated copy.
    with TemporaryDirectory() as tmp:
        p=Path(tmp);A=(Z([1,9,2]),Z([7,5]));R=mod.tensor(9)
        a=p/'input.tensor'; mod.write_record(a,9,A)
        b=p/'out.json';out=p/'out.tensor'
        assert compute(mod,a,a,4,3,p/'parts',b)
        assert compute(mod,b,a,1,3,p/'more',out)
        assert mod.read_record(out)==(9,R.mul(R.mul(A,R.conjugate(A,4)),A))
    print("12 exact lazy cyclic products with restart, plus a no-copy manifest chain")

if __name__=='__main__':
    p=ArgumentParser(__doc__)
    p.add_argument('tensor_helper',type=Path);p.add_argument('--left',type=Path)
    p.add_argument('--right',type=Path);p.add_argument('--exponent',type=int,default=1)
    p.add_argument('--width',type=int,default=8);p.add_argument('--parts',type=Path)
    p.add_argument('--output',type=Path);p.add_argument('--checkpoint-every',type=int,default=4)
    p.add_argument('--max-blocks',type=int)
    args=p.parse_args();mod=helper(args.tensor_helper)
    if args.left is None:controls(mod)
    else:
        assert args.right and args.parts and args.output
        done=compute(mod,args.left,args.right,args.exponent,args.width,args.parts,args.output,
                     args.checkpoint_every,args.max_blocks)
        if not done:print("Partial state only; no completed tensor was emitted.")
