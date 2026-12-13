#!/usr/bin/env python3
"""Bounded-input-memory wild q²-to-q norm close, preserving exact restart."""
from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import monotonic
import json
import resource
from flint import fmpz_poly as Z
from sympy import isprime
from check_packet_collision_ledger import helper
from check_staged_cyclic_product import PairInput

def sha(path):
    with path.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()

def atomic_json(path, payload):
    tmp=path.with_suffix('.next')
    tmp.write_text(json.dumps(payload,sort_keys=True))
    tmp.replace(path)

class Sections:
    def __init__(self,path,q):
        self.q=q
        self.manifest=None
        self.context={'source':sha(path)}
        if path.suffix=='.json':
            s=json.loads(path.read_text())
            if s.get('format')=='wild-q2-section-directory-v1':
                assert s['prime']==q
                entries=s['sections']
                assert len(entries)==q
                self.manifest=[]
                for row in entries:
                    p=(path.parent/row['path']).resolve()
                    assert p.is_relative_to(path.parent.resolve())
                    self.manifest.append((p,row['sha256']))
                return
        self.input=PairInput(path)
        assert self.input.d==q*q
        if path.suffix=='.json':
            # PairInput has verified each member against the manifest.
            self.context['components']=[m['sha256'] for m in json.loads(path.read_text())['components']]

    def read(self,mod,r):
        q=self.q
        assert 0<=r<q
        if self.manifest is not None:
            p,h=self.manifest[r]
            assert sha(p)==h
            d,v=mod.read_record(p)
            assert d==q and len(v)==2 and all(f.degree()<q for f in v)
            return v
        out=[]
        for rec,field_index in self.input.refs:
            f=rec.file
            field=rec.fields[field_index]
            v=[]
            for i in range(r,len(field),q):
                offset,length=field[i]
                f.seek(offset)
                b=f.read(length); assert len(b)==length
                v.append(int.from_bytes(b,'little',signed=True))
            out.append(Z(v))
        return tuple(out)

def split(mod,source,manifest,q):
    low=mod.tensor(q)
    src=Sections(source,q)
    assert src.manifest is None
    assert not manifest.exists()
    names=[]
    for i in range(q):
        dst=manifest.parent/f'{manifest.stem}-section-{i}.tensor'
        mod.write_record(dst,q,tuple(low.reduce(p) for p in src.read(mod,i)))
        names.append({'path':dst.name,'sha256':sha(dst)})
    atomic_json(manifest,{'format':'wild-q2-section-directory-v1',
                          'prime':q,'sections':names,'source':src.context})

def split_one(mod,source,dest,q,r):
    low=mod.tensor(q)
    src=Sections(source,q)
    assert src.manifest is None and 0<=r<q
    mod.write_record(dest,q,tuple(low.reduce(p) for p in src.read(mod,r)))
    print('section',r,'source',src.context,'output',sha(dest),flush=True)

def close(mod,left,right,q,shift,parts,out,max_terms=None,row=0):
    assert q>2 and isprime(q) and 0<=row<q and (max_terms is None or max_terms>=0)
    lhs,rhs=Sections(left,q),Sections(right,q)
    R=mod.tensor(q)
    parts.mkdir(parents=True,exist_ok=True)
    src,state=parts/'source.json',parts/'state.tensor'
    want={'left':lhs.context,'right':rhs.context,'prime':q,'shift':shift%q,'row':row,'format':1}
    if src.exists(): assert want==json.loads(src.read_text()),'source/shift differs'
    else:
        assert not any(parts.iterdir()),'new checkpoint directory must be empty'
        atomic_json(src,want)
    V,J,k=Z([0]),Z([0]),0
    if state.exists():
        d,z=mod.read_record(state)
        assert d==q and len(z)==3 and z[2].degree()<=0
        V,J,k=z[0],z[1],int(z[2][0])
        assert 0<=k<=q
    end=q if max_terms is None else min(q,k+max_terms)
    for i in range(k,end):
        t=monotonic()
        j=(row-i)%q
        A=tuple(R.reduce(x) for x in lhs.read(mod,i))
        B=tuple(R.reduce(mod.rotate(x,shift*j,q)) for x in rhs.read(mod,j))
        W,K=R.mul(A,B)
        carry=(i+j)//q
        V=R.reduce(V+mod.rotate(W,carry,q))
        J=R.reduce(J+mod.rotate(K,carry,q))
        mod.write_record(state,q,(V,J,Z([i+1])))
        print('wild-channel',i+1,q,round(monotonic()-t,3),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    if end==q:
        mod.write_record(out,q,(V,J))
        return True
    return False

def tests(mod):
    r=Random(211)
    count=0
    for q in (3,5,7,11):
        ring=mod.tensor(q*q)
        for k in range(4):
            AB=[tuple(ring.reduce(Z([r.randrange(-100,101) for _ in range(q*q)]))
                      for _ in range(2)) for _ in range(2)]
            with TemporaryDirectory() as t:
                p=Path(t);x,y=p/'a.tensor',p/'b.tensor'
                mod.write_record(x,q*q,AB[0]); mod.write_record(y,q*q,AB[1])
                if k%2==0:
                    x2,y2=p/'al.json',p/'bl.json'
                    split(mod,x,x2,q);split(mod,y,y2,q)
                    x.unlink(); y.unlink()
                    x,y=x2,y2
                shift=r.randrange(q)
                out=p/'out.tensor'
                assert not close(mod,x,y,q,shift,p/'state',out,max_terms=1)
                assert close(mod,x,y,q,shift,p/'state',out)
                assert mod.read_record(out)==(q,ring.project(AB[0],ring.conjugate(AB[1],1+q*shift),q))
                count+=1
    # The other rows carry the full wild product as individually restartable files.
    for q in (3,5,11):
        ring=mod.tensor(q*q)
        AB=[tuple(ring.reduce(Z([r.randrange(-100,101) for _ in range(q*q)]))
                  for _ in range(2)) for _ in range(2)]
        shift=2
        with TemporaryDirectory() as t:
            base=Path(t); x,y=base/'x.tensor',base/'y.tensor'
            mod.write_record(x,q*q,AB[0]);mod.write_record(y,q*q,AB[1])
            polys=[[0]*(q*q) for _ in range(2)]
            for i in range(q):
                out=base/f'row-{i}.tensor'
                assert close(mod,x,y,q,shift,base/f'row-{i}',out,row=i)
                d,rec=mod.read_record(out)
                assert d==q
                for f,values in zip(rec,polys,strict=True):
                    for j,u in enumerate(f):values[i+q*j]=u
            assert tuple(ring.reduce(Z(p)) for p in polys)==ring.mul(AB[0],ring.conjugate(AB[1],1+q*shift))
    print(count,'exact eager/streaming projection comparisons with restart and split-file restore; 3 full rowwise product comparisons')

if __name__=='__main__':
    p=ArgumentParser(__doc__)
    p.add_argument('tensor_helper',type=Path)
    p.add_argument('--prime',type=int)
    p.add_argument('--left',type=Path)
    p.add_argument('--right',type=Path)
    p.add_argument('--shift',type=int,default=0)
    p.add_argument('--parts',type=Path)
    p.add_argument('--output',type=Path)
    p.add_argument('--max-terms',type=int)
    p.add_argument('--split',type=Path)
    p.add_argument('--row',type=int)
    args=p.parse_args(); M=helper(args.tensor_helper)
    if args.split:
        assert args.prime and args.output
        if args.row is None: split(M,args.split,args.output,args.prime)
        else: split_one(M,args.split,args.output,args.prime,args.row)
    elif args.left:
        assert args.prime and args.right and args.parts and args.output
        if not close(M,args.left,args.right,args.prime,args.shift,args.parts,args.output,args.max_terms,args.row or 0):
            print('Partial state saved; absolute packet is not yet computed.')
    else: tests(M)
