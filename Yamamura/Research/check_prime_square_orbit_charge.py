from math import lcm
from functools import reduce

def det(M,m,q):
    M=[r[:] for r in M]; d=1
    for i in range(len(M)):
        j=next(j for j in range(i,len(M)) if M[j][i]%q)
        if j!=i: M[i],M[j]=M[j],M[i]; d=-d
        a=M[i][i]%m; d=d*a%m; inv=pow(a,-1,m)
        for j in range(i+1,len(M)):
            c=M[j][i]*inv%m
            if c:
                for k in range(i+1,len(M)): M[j][k]=(M[j][k]-c*M[i][k])%m
    return d%m

def normalized_norm(q,step):
    n=q*q; m=q**4; d=(q-1)*step; a=[0]*(n+1)
    a[0]=q*q
    for k in range(1,n+1):
        j=k; v=0
        while j%q==0: j//=q; v+=1
        a[k]=q**(2-v)*pow(j,-1,m)%m
    cols=[]
    for s in range(d):
        c=[0]*s+a[:]
        for i in range(len(c)-1,d-1,-1):
            z=c[i]%m
            if z:
                for t in range(q-1): c[i-d+t*step]=(c[i-d+t*step]-z)%m
        cols.append((c+[0]*d)[:d])
    return det(list(map(list,zip(*cols))),m,q)

for q in [5,7,11,13,17]:
    m=q**4; H=sum(pow(j,-1,m) for j in range(1,q))%m
    low=normalized_norm(q,1); high=normalized_norm(q,q)
    assert low==(1+q*q*(q-1)+q*(q-1)*H)%m,(q,low,H)
    assert high==(1-q**3)%m,(q,high)
    print(q,low,high)
    u=reduce(lcm,range(1,q*q+1),1)//(q*q)
    a=pow(u,q-1,q**3)
    A0=(a-1)//q%q; B0=(a-1)//(q*q)%q
    S0=pow(u,q*(q-1),m)*high%m
    assert S0%q**2==1
    assert ((S0-1)//q**2)%q**2==(A0+q*(B0+(q-1)//2*A0*A0-1))%q**2
    for gamma in range(q*q):
        t=gamma*pow(2,-1,q*q)%q**2
        v=1+q*q*t
        assert (v*v-1)//q**2%q**2==gamma
        assert (-v)**2%m==v*v%m
        reps=[z if z%2 else z+m for z in (v%m,(-v)%m)]
        assert min(reps)==1 if gamma==0 else min(reps)>=2*q*q-1
print('All determinant and orbit charge controls passed')
