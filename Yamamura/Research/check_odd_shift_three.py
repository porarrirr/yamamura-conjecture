import sys, math
from sympy import primerange, n_order, factorint, legendre_symbol, cyclotomic_poly, Symbol, sqrt_mod, Poly
from collections import defaultdict
P=int(sys.argv[1]) if len(sys.argv)>1 else 200000
S=int(sys.argv[2]) if len(sys.argv)>2 else 100000
x=Symbol('x')
def sf(d): return all(e==1 for e in factorint(d).values())
def hard(n):
    q=1<<(n.bit_length()-1)
    return 6*q<=4*n<7*q

controls=0; factors=0; plus_ex=[]
for d in range(3,152,2):
    if not sf(d): continue
    c=int(cyclotomic_poly(d,x).subs(x,2)); assert c%12==7
    controls+=1
    if d>65: continue
    ff=factorint(c); factors+=1
    E=[(int(p),int(a)) for p,a in ff.items() if n_order(2,p)!=d]
    assert len(E)<=1
    if E:
        p,a=E[0]; assert p==max(factorint(d)) and a==1 and n_order(2,p)==d//p
    neg=[int(p) for p,a in ff.items() if a%2 and legendre_symbol(3,p)==-1 and n_order(2,p)==d]
    if sqrt_mod(3,d,all_roots=True): assert neg, (d,ff)
    if sqrt_mod(-3,d,all_roots=True) and not neg: plus_ex.append((d,ff))
print('cyclotomic controls',controls,'factorizations',factors,'plus exceptions',plus_ex)

sets={k:defaultdict(list) for k in ('minus3','plus3','minus1','plus1','minus2')}
def add(k,p,d,e,q,residues,mod):
    lo=math.isqrt(2*q-1)+1; hi=min(S,math.isqrt(3*q-1))
    if lo>hi:return
    for a in residues:
        a=int(a); first=lo+(a-lo)%mod
        if first%2==0:first+=mod
        for s in range(first,hi+1,2*mod):
            if s<3:continue
            n=s*s; c=(pow(2,n,p)+1)*pow(3,-1,p)%p
            assert pow(c,(p-1)//2,p)==p-1,(k,p,d,e,s,c)
            sets[k][s].append((int(p),d,e))
for p in primerange(5,P+1):
    p=int(p); d=int(n_order(2,p))
    routes=[]
    if d>1 and d%2 and p%24 in (7,17) and sf(d):
        routes=[('minus3',sqrt_mod(3,d,all_roots=True),d),('plus3',sqrt_mod(-3,d,all_roots=True),d),('minus1',[0],d)]
    elif p%8==3 and d%2==0 and d//2%2 and d//2>1 and sf(d//2):
        r=d//2; routes=[('plus1',sqrt_mod(-1,r,all_roots=True),r),('minus2',sqrt_mod(2,r,all_roots=True),r)]
    if not routes:continue
    q=p;e=1
    while 2*q<=S*S:
        for k,rr,m in routes:add(k,p,m,e,q,rr,m)
        q*=p;e+=1
base=set(sets['minus1'])|set(sets['plus1'])|set(sets['minus2'])
for k,v in sets.items():
    print(k,'triples',sum(map(len,v.values())),'roots',len(v),'hard',sum(hard(s*s) for s in v),'ramified',sum(p!=0 and s%p==0 for s,rows in v.items() for p,d,e in rows))
new=(set(sets['minus3'])|set(sets['plus3']))-base
print('new vs restricted prior union',len(new),'hard',sum(hard(s*s) for s in new))
for s in sorted(s for s in new if hard(s*s))[:12]: print('new hard',s,s*s,sets['minus3'].get(s),sets['plus3'].get(s))

checks=0
for k in ('minus3','plus3'):
    for s,rows in sorted(sets[k].items()):
        if s*s>1200:break
        n=s*s
        for p,d,e in rows:
            q=p**e; coeff=[q%p]
            for j in range(1,n+1):
                a=j; v=0
                while a%p==0:a//=p;v+=1
                coeff.append(pow(p,e-v,p)*pow(a,-1,p)%p)
            G=Poly.from_list([1]*n,x,modulus=p); A=Poly.from_list(coeff[::-1],x,modulus=p)
            z=int(G.resultant(A))%p
            expected=pow(pow(2,-1,p),n-1,p)*(pow(2,n,p)+1)*pow(3,-1,p)%p
            assert z==expected,(n,p,z,expected)
            assert pow(z,(p-1)//2,p)==p-1
            checks+=1
print('independent modular resultants',checks)

assert factorint((49-3)//2)=={23:1} and factorint((49+3)//4)=={13:1}
assert 2*(2*13+1)>49
assert int(cyclotomic_poly(10,x).subs(x,2))==11
assert 3*11<49<2*11**2
assert pow((pow(2,49,19)+1)*pow(3,-1,19)%19,9,19)==18
print('n=49 excludes both restricted odd-shift routes and all three earlier restricted routes')
