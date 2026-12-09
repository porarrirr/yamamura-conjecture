#!/usr/bin/env python3
"""Regenerate/check the Lean witness shards; no nonstandard dependencies."""
from argparse import ArgumentParser
from pathlib import Path

parser=ArgumentParser(description=__doc__)
parser.add_argument('--write',action='store_true',help='regenerate rather than compare Lean files')
args=parser.parse_args()
outdir=Path(__file__).resolve().parent

def emit(path,text):
 target=outdir/path
 if args.write:target.write_text(text,encoding='utf-8')
 elif target.read_text(encoding='utf-8')!=text:raise SystemExit(f'Source differs: {path}')

from math import isqrt

def prime(n):
 return n>=2 and (n==2 or n%2 and all(n%d for d in range(3,isqrt(n)+1,2)))
def norm(n,p):
 c=3*pow(2,-1,p)%p
 def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
 def mul(x,y):
  a,b=x;d,e=y
  return ((a*d-3*b*e)%p,(a*e+b*d-c*b*e)%p)
 a,s=(1,0),(0,0)
 for b in bin(n)[2:]:
  a,s=mul(a,a),add(s,mul(a,s))
  # Python simultaneous assignment uses the old a.
  if b=='1':
   a,s=mul(a,(0,1)),add(s,a)
 r,z=s
 return (r*r-c*r*z+3*z*z)%p
def norm_by_trace(n,p):
 # X^2 + (3/2) X + 3, with H(1)=11/2. Use the
 # companion-matrix trace and determinant of X^n-I.
 c=3*pow(2,-1,p)%p
 def mm(A,B):
  return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2))%p
               for i in range(2) for j in range(2))
 A=(0,(-3)%p,1,(-c)%p);B=(1,0,0,1);e=n
 while e:
  if e&1:B=mm(B,A)
  A=mm(A,A);e//=2
 return ((pow(3,n,p)-B[0]-B[3]+1)*pow((1+c+3)%p,-1,p))%p
rows=[]
for q in range(7095,7663,2):
 n=q*q
 for p in range(n//4+1,n//3+1):
  if p%2 and prime(p) and pow(norm(n,p),(p-1)//2,p)==p-1:
   assert p<=4096**2 and norm(n,p)==norm_by_trace(n,p)
   rows.append([q,p]);break
 else:raise ValueError(q)
lower,upper,chunk=7095,7663,72
bounds=list(range(lower,upper,chunk))+[upper]
base='HardDyadicOddSquareBlock'
for i,(l,h) in enumerate(zip(bounds,bounds[1:])):
 es=[(q,w) for q,w in rows if l<=q<h]
 assert [q for q,_ in es]==list(range(l,h,2))
 imports=('public import Yamamura.Research.BandExecutableExamples\npublic import Yamamura.Research.OddSquareBandTwoPrefix' if i==0
  else f'public import Yamamura.Research.{base}{i-1}')
 pre=f"""module
{imports}

@[expose] public section

namespace Yamamura.Research.{base}

open BandExecutableExamples
"""
 out=[pre]
 for q,w in es:
  out.append(f"""
private local instance witnessPrime{q} : Fact (Nat.Prime {w}) :=
  ⟨OddSquareBandTwoPrefix.primeCheck_sound (by decide +kernel)⟩

private theorem degree{q} :
    ¬ IsSquare ((Yamamura.truncatedLog ({q}^2)).discr) := by
  apply discr_nonsquare_of_evaluable_witness (p := {w}) (e := 1) <;> decide +kernel
""")
 lit='['+', '.join(str(q) for q,_ in es)+']'
 cases=' | '.join('rfl' for _ in es)
 out.append(f"""
private theorem roots{i} : List.range' {l} {len(es)} 2 = {lit} := by decide +kernel

theorem shard{i} (q : ℕ) (hq : Odd q) (hl : {l}≤q) (hh : q<{h}) :
    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by
  have hm : q ∈ List.range' {l} {len(es)} 2 := by
    obtain ⟨t,ht⟩ := hq
    apply List.mem_range'.2
    exact ⟨(q-{l})/2,by omega,by omega⟩
  rw [roots{i}] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with {cases}
""")
 out.extend(f'  · exact degree{q}\n' for q,_ in es)
 out.append(f'\nend Yamamura.Research.{base}\n')
 emit(f'{base}{i}.lean',''.join(out))

emit("HardDyadicOddSquareBlock.lean",'module\npublic import Yamamura.Research.HardDyadicOddSquareBlock7\nimport Mathlib.Tactic.NormNum\n\n@[expose] public section\n\nnamespace Yamamura.Research.HardDyadicOddSquareBlock\n\ntheorem nonsquare_in_window {q : ℕ} (hq : Odd q) (hl : 7095≤q) (hh : q≤7662) :\n    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by\n  by_cases h0 : q<7167\n  · exact shard0 q hq (by omega) h0\n  by_cases h1 : q<7239\n  · exact shard1 q hq (by omega) h1\n  by_cases h2 : q<7311\n  · exact shard2 q hq (by omega) h2\n  by_cases h3 : q<7383\n  · exact shard3 q hq (by omega) h3\n  by_cases h4 : q<7455\n  · exact shard4 q hq (by omega) h4\n  by_cases h5 : q<7527\n  · exact shard5 q hq (by omega) h5\n  by_cases h6 : q<7599\n  · exact shard6 q hq (by omega) h6\n  exact shard7 q hq (by omega) (by omega)\n\n/-- Complete hard odd-square coverage between the old cutoff and\nroot 10,000. The dyadic hypotheses force k=25; witness primality and the\nexhaustive witness table are checked in the kernel. -/\ntheorem nonsquare_of_hard_odd_6002_10000 {q k : ℕ}\n    (hq : Odd q) (hl : 6002≤q) (hh : q≤10000)\n    (h1 : 6*2^k≤4*q^2) (h2 : 4*q^2<7*2^k) :\n    ¬ IsSquare ((Yamamura.truncatedLog (q^2)).discr) := by\n  have hlo : 6002^2≤q^2 := Nat.pow_le_pow_left hl 2\n  have hhi : q^2≤10000^2 := Nat.pow_le_pow_left hh 2\n  have hk25 : 25≤k := by\n    by_contra! he\n    have h := Nat.pow_le_pow_right (by decide : 0<2) (show k≤24 by omega)\n    norm_num at hlo h\n    omega\n  have hk26 : k<26 := by\n    by_contra! he\n    have h := Nat.pow_le_pow_right (by decide : 0<2) he\n    norm_num at hhi h\n    omega\n  have hk : k=25 := by omega\n  subst k\n  apply nonsquare_in_window hq\n  · by_contra! h\n    have hh := Nat.pow_le_pow_left (show q≤7094 by omega) 2\n    norm_num at hh h1\n    omega\n  · by_contra! h\n    have hh := Nat.pow_le_pow_left (show 7663≤q by omega) 2\n    norm_num at hh h2\n    omega\n\nend Yamamura.Research.HardDyadicOddSquareBlock\n')
print(f"{len(rows)} exact third-band witnesses verified; max 4p-q² = {max(4*p-q*q for q,p in rows)}")
