"""Independent exact arithmetic checks for the large-prime cluster lift."""
import math
import sympy as s
x = s.Symbol('x')
def val(y,p):
    y=s.Rational(y)
    if not y: return math.inf
    def v(a):
        a=abs(int(a)); z=0
        while a%p==0: a//=p; z+=1
        return z
    return v(y.p)-v(y.q)
def h(m): return sum(x**j/s.Integer(j) for j in range(1,m+1))
def g(m): return sum(x**j for j in range(m))
def predict(m,p,a):
    B=h(m)+(p if a==1 else 0)
    u=val(s.resultant(g(m),B,x),p)
    w=val(B.subs(x,1),p)
    if u>1 or (w>1 and a!=1): return None
    # a=1 and w>=2: primitive p roots give total valuation p
    c=p if w>1 else (p**a-1)*w
    return p**a*u+c
def exact(m,p,a):
    n=m*p**a
    L=math.lcm(*range(1,n+1))
    A=L+sum((L//k)*x**k for k in range(1,n+1))
    return val(s.resultant(g(n),A,x),p)

if __name__=='__main__':
    count=0; singular=0; skipped=0
    for m in range(1,12,2):
        for p in list(s.primerange(max(m+1,3),32)):
            for a in (1,2,3):
                if m*p**a>100: continue
                pred=predict(m,p,a)
                if pred is None: skipped+=1; continue
                actual=exact(m,p,a)
                assert actual==pred,(m,p,a,pred,actual)
                count+=1; singular+=bool(pred)
                if pred: print('singular',m,p,a,'v(R)=',pred)
    print('matched',count,'singular',singular,'skipped',skipped)
    for m,p,a in [(3,11,1),(5,137,1),(7,11,1),(9,7129,1),(9,37,2),(9,229,2),(9,367,2)]:
        pred=predict(m,p,a)
        assert pred is not None and (a+pred)%2==1
        print('certificate',m,p,a,'n=',m*p**a,'v(R)=',pred,'v(disc)=',a-(m*p**a-1)*a+pred)
