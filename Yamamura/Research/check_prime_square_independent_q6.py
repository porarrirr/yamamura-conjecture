def norm(q, d, k):
    # Multiplication determinant in (Z/q^k)[X]/Phi_d, d=q or q^2.
    M = q**k
    n = q*q
    step = d//q
    deg = d-step
    a = [0]*d
    a[0] = q*q
    for j in range(1,n+1):
        t,e=j,0
        while t%q==0:
            t//=q; e+=1
        a[j%d]=(a[j%d]+q**(2-e)*pow(t,-1,M))%M
    def red(a):
        for j in range(d-1,deg-1,-1):
            c=a[j]
            if c:
                for i in range(1,q):
                    a[j-i*step]=(a[j-i*step]-c)%M
        return a[:deg]
    mat=[[] for _ in range(deg)]
    for j in range(deg):
        col=red(a[-j:]+a[:-j] if j else a[:])
        for i,v in enumerate(col):
            mat[i].append(v)
    det=1
    for j in range(deg):
        p=mat[j][j]
        assert p%q==1
        det=det*p%M
        inv=pow(p,-1,M); row=mat[j]
        for i in range(j+1,deg):
            r=mat[i]; t=r[j]*inv%M
            if t:
                for l in range(j+1,deg):
                    r[l]=(r[l]-t*row[l])%M
    return det


def main():
    for q in (5,7,11,13,17,19,23):
        M=q**6
        H=sum(pow(i,-1,M) for i in range(1,q))%M
        assert H%q**2==0
        R=norm(q,q,6)
        S=norm(q,q*q,6)
        r0=(1+(q-1)*q*q+(q-1)*q*H+q**4*((q-1)*(q-2)//2))%q**5
        s0=(1+q**3*(q-1)-q*q*H+q**3*(q-1)*H+q**5*pow(2,-1,M))%M
        assert R%q**5==r0, (q,R,r0)
        assert S==s0, (q,S,s0)
        assert (S*pow(pow(R,q,M),-1,M))%M==(1-2*q**3*H)%M
        assert S%q**5==pow(R,q,q**5)
        print(q, 'H/q^2 mod q:', H//q**2%q, 'ratio coefficient:',(-2*(H//q**2))%q)
    print('PASS: seven lower, seven upper, seven ratio and seven mod-q^5 comparisons')


if __name__=='__main__':
    main()
