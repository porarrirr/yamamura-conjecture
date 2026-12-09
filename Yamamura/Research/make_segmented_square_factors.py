from sympy import Poly, Symbol, primerange
x=Symbol('x')
for p in primerange(3, 48):
    for m in range(1,p):
        h=Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1)),x,modulus=p)
        _, fs=h.factor_list()
        print(p,m,len(fs),end=' ')
        for f,e in fs:
            print(e,f.degree(),*[int(c)%p for c in reversed(f.all_coeffs())],end=' ')
        print()
