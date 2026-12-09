"""Exact F_7 arithmetic, independent direct quotient checks; Python 3.13.5."""
P=7

def det(rows):
    a=[r[:] for r in rows]; ans=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]%P),None)
        if j is None: return 0
        if i!=j: a[i],a[j]=a[j],a[i]; ans=-ans
        pivot=a[i][i]%P; ans=ans*pivot%P
        inv=pow(pivot,-1,P)
        for j in range(i+1,len(a)):
            c=a[j][i]*inv%P
            if c:
                for k in range(i+1,len(a)): a[j][k]=(a[j][k]-c*a[i][k])%P
            a[j][i]=0
    return ans%P

def mul_x(v,b):
    c=v[-1]
    return [((v[i-1] if i else 0)-c*b[i])%P for i in range(len(v))]

def norm_res(d,m):
    if m==1: return 1
    # B=H_m/X, made monic. Compute G_d mod B by recurrence.
    c=pow(m,-1,P); b=[m*pow(i,-1,P)%P for i in range(1,m)]
    v=[1]+[0]*(m-2); g=[0]*(m-1)
    for _ in range(d):
        g=[(x+y)%P for x,y in zip(g,v)]; v=mul_x(v,b)
    cols=[]
    for _ in range(m-1): cols.append(g); g=mul_x(g,b)
    return pow(c,d-1,P)*det(list(map(list,zip(*cols))))%P

def direct(n):
    q=1
    while 7*q<=n: q*=7
    assert q>=7
    # Construct qF_n coefficient by coefficient, independently of Frobenius.
    c=[0]*n; c[0]=q%P
    for k in range(1,n+1):
        u=k; z=q
        while u%P==0: u//=P; z//=P
        c[k%n]=(c[k%n]+z*pow(u,-1,P))%P
    return det([[(c[(i-j)%n]-c[(n-1-j)%n])%P for j in range(n-1)] for i in range(n-1)])

def period_check(m,t):
    b=[m*pow(i,-1,P)%P for i in range(1,m)]
    one=[1]+[0]*(m-2); v=one[:]; g=[0]*(m-1)
    for _ in range(t):
        g=[(x+y)%P for x,y in zip(g,v)]; v=mul_x(v,b)
    assert v==one and not any(g),(m,t,v,g)

def reduced(n):
    q=1
    while q*P<=n:q*=P
    m=n//q; d=n
    while d%P==0:d//=P
    if d!=n and m==6:return 0
    return norm_res(d,m)

def main():
    assert pow(3,3,7)==6 and pow(5,3,7)==6
    for m,t in [(2,6),(3,48),(4,6),(5,2400)]:
        # m=4 has a repeated root at -1; X^6 != 1 mod B_4.
        # Its determinant character is handled by factorization instead.
        if m!=4:period_check(m,t)
    nonsq={3,5,6}
    for m,t in [(2,6),(3,48),(5,2400)]:
        classes=sorted({s*s%t for s in range(1,t,2)})
        vals={d:norm_res(d,m) for d in classes}
        assert all(vals.values()), (m,vals)
        bad=[d for d in classes if vals[d] in nonsq]
        print('m',m,'period',t,'square classes',len(classes),'nonsquare',bad)
    assert pow(9,21,2400)==9
    assert pow(9,1,48)==9 and pow(9,2,48)==33 and pow(9,3,48)==9
    got=[]
    for k in range(1,21):
        d=pow(9,k,2400)
        if norm_res(d,5) in nonsq:got.append(k)
    assert got==[3,9,10,11,18,19],got
    count=0
    for n in sorted(set(range(7,66,2))|{81,121,169,225}):
        # compare actual residue, not just its quadratic character
        a,b=direct(n),reduced(n)
        assert a==b,(n,a,b)
        count+=1
    # m4: exact character for all odd square residue classes in a broad range.
    for s in range(1,50,2):
        assert (norm_res(s*s,4) in nonsq)==(s%3==0)
    # m6: unramified square degrees cannot give a unit nonsquare.
    for s in range(1,50,2):
        if s%7:assert norm_res(s*s,6) in {1,2,4}
    print('m5 exponents for 9^k:',got,'; direct determinants:',count)

if __name__=='__main__':main()
