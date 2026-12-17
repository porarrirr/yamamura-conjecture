// Exact fourth-band counts. Compile with assertions and GNU C++17.
// The p^3 step uses signed 128-bit integers and add-and-double multiplication.
#ifdef NDEBUG
#error "This verifier needs assertions."
#endif
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using I = std::int64_t;
constexpr I p = 86093443, q = p*p, d = 43046721;
constexpr I x = 50500327, y = 41325464, z = 22965465;
std::vector<signed char> chi(p, -1);

I mul2(I a, I b) {
    I c = 0;
    while (b) {
        if (b & 1) c = (c+a) % q;
        a = (a+a) % q;
        b /= 2;
    }
    return c;
}

I power(I a, I b, I m = p) {
    I c = 1;
    a = (a%m + m) % m;
    while (b) {
        if (b & 1) c = m == p ? c*a % p : mul2(c, a);
        a = m == p ? a*a % p : mul2(a, a);
        b /= 2;
    }
    return c;
}

I harmonic(I a) {
    I s = 1 - power(a,p,q) - power(1-a,p,q);
    assert(s % p == 0);
    return (s/p + 2*p) % p;
}

// U_a(0) = H_4(Teich(a))/p + (1+a+a^2+a^3)*H_{p-1}(a).
I start(I a) {
    I v = power(a,p,q), b = 0, c = 0;
    for (I i = 1; i <= 4; ++i) {
        b = (b + mul2(power(v,i,q), power(i,p*(p-1)-1,q))) % q;
        c += power(a,i-1);
    }
    assert(b % p == 0);
    return (b/p + c*harmonic(a)) % p;
}

// Independent endpoint at j = d-4 by splitting the finite log into even terms.
I endpoint(I a) {
    I b = power(a,(p+1)/4);
    assert(b*b%p == a);
    I h = harmonic(b) + harmonic(-b);
    for (I i = d-3; i <= d; ++i)
        h -= power(a,i)*power(i,p-2)%p;
    return (start(a) + power(a,4)*((h+4*p)%p)) % p;
}

void check_parameters() {
    for (I i = 2; i*i <= p; ++i) assert(p%i);
    assert(p == 2*d+1 && d == power(3,16));
    assert(x != y && x != z && y != z);
    for (I a : {x,y,z})
        assert((3*power(a,3)+4*power(a,2)+6*a+12)%p == 0);
    assert(power(x,d)==1 && power(x,d/3)!=1);
    assert(power(y,d/3)==1 && power(y,d/9)!=1);
    assert(power(z,d)==p-1);
    chi[0] = 0;
    for (I i = 1; i <= d; ++i) chi[i*i%p] = 1;
    assert(chi[p-1] == -1);
}

// For v_3(m)=i<8, square exponents modulo d are 3^(2i)*(1+3k).
// Each has 2*3^i preimages modulo d. The parity of m fixes the sign of z.
I noncontacts() {
    I denom = (x-1)*(y-1)%p*(z-1)%p;
    I total = 0, neg = 0;
    for (I t = 1; t < 6561; t *= 3) {
        I e = t*t, len = d/(3*e);
        I a = power(x,e), b = power(y,e), c = power(p-z,e);
        I da = power(a,3), db = power(b,3), dc = power(c,3), count = 0;
        for (I k = 0; k < len; ++k) {
            I v = (a-1)*(b-1)%p*(p-1-c)%p;
            assert(v);
            if (chi[v]*chi[denom] < 0) ++count;
            a = a*da%p;
            b = b*db%p;
            c = c*dc%p;
        }
        std::cout << "3^i, negative exponents, all exponents: "
                  << t << " " << count << " " << len << "\n";
        neg += 2*t*count;
        total += 2*t*len;
    }
    assert(total == d-6561);
    std::cout << "negative and total noncontact root classes: " << neg << " " << total << "\n";
    return neg;
}

I contacts() {
    I D = (x-1)*(y-1)%p*(z-1)%p*(p+z-x)%p*(p+z-y)%p;
    assert(D == 6307979);
    I a = start(x), b = start(y), u = power(x,4), v = power(y,4), fact = 1;
    std::cout << "initial pair: " << a << " " << b << "\n";
    I neg = 0, pos = 0, unknown = 0, run = 0, longest = 0, last = -1;
    for (I j = 0; j < p; ++j) {
        if (j) {
            u = u*x%p;
            v = v*y%p;
            a = (j*a + fact*u)%p;
            b = (j*b + fact*v)%p;
            fact = fact*j%p;
        }
        // a,b are j! times the two U values. Their common factor squares out.
        if (j == d-4) {
            assert(a == endpoint(x)*fact%p && b == endpoint(y)*fact%p);
            assert(endpoint(x)+1 == 33025450 && endpoint(y)+1 == 67283065);
            assert(chi[(endpoint(x)+1)*(endpoint(y)+1)%p]*chi[2*D%p] == -1);
            std::cout << "U pair at d-4: " << endpoint(x) << " " << endpoint(y) << "\n";
        }
        I sign = chi[a*b%p]*chi[2*D%p];
        if (sign == 0) {
            ++unknown;
            assert(j == 6574325 && a != 0 && b == 0);
            std::cout << "singular digit, vanished at: " << j
                      << (a==0 ? " x" : "") << (b==0 ? " y" : "") << "\n";
        } else if (sign == -1) ++neg;
        else ++pos;
        run = sign == -1 ? run+1 : 0;
        if (run > longest) longest = run, last = j;
    }
    assert(unknown == 1 && neg+pos+unknown == p && fact == p-1);
    std::cout << "negative, positive, undecided digits: " << neg << " "
              << pos << " " << unknown << "\n";
    std::cout << "longest negative run and first location: " << longest << " "
              << last-longest+1 << " " << last << "\n";
    return neg;
}

// Second digit j0 leaves the y unit undetermined. The third digit
// resolves it for every continuation. With n=p^h*(4+j0/p+...), h>=3,
// put A=4p+j0. We need p*H_A(Teich(y)) modulo p^3.
using W = __int128_t;
constexpr W cube = W(q)*p;
constexpr I j0 = 6574325, A = 4*p+j0;

I fast_mul2(I a, I b) { return W(a)*b % q; }
W mul3(W a, W b) {
    W c = 0;
    while (b) {
        if (b & 1) c = (c+a)%cube;
        a = (a+a)%cube;
        b /= 2;
    }
    return c;
}

W power3(W a, W b) {
    W c = 1;
    while (b) {
        if (b & 1) c = mul3(c,a);
        a = mul3(a,a);
        b /= 2;
    }
    return c;
}

void third_digit() {
    I t = power(y,p,q), u = 1, f = 1, T = 0, L = 0;
    I H = 0, S = 0, E = 0, G = 0;
    // At k, T is k! H_k(t) mod p^2 and L is (k!)^2 sum y^i/i^2 mod p.
    for (I k = 1; k < p; ++k) {
        u = fast_mul2(u,t);
        T = (fast_mul2(T,k) + fast_mul2(f,u))%q;
        L = ((k*k%p)*L + (f%p)*(f%p)%p*(u%p))%p;
        f = fast_mul2(f,k);
        if (k == j0 || k == p-1) {
            I r = power(f,q-p-1,q);
            I h = fast_mul2(T,r), s = L*(r%p)%p*(r%p)%p;
            std::cout << "index, first and second reciprocal sums: " << k << " "
                      << h << " " << s << "\n";
            if (k == j0) E=h, G=s;
            else H=h, S=s;
        }
    }
    assert(H%p == harmonic(y));
    W tau = power3(y,q), base = 0;
    assert(tau%q == t && power3(tau,p) == tau);
    for (I k = 1; k <= 4; ++k)
        base = (base + mul3(power3(tau,k),power3(k,cube-q-1)))%cube;
    W b = base;
    for (I k = 0; k <= 4; ++k) {
        I h = k==4 ? E : H, s = k==4 ? G : S;
        I r = fast_mul2(power(t,k,q),(h+4*q-k*p*s)%q);
        b = (b+W(p)*r)%cube;
    }
    // Independent evaluation of all terms with p not dividing the index.
    f = u = 1;
    T = 0;
    for (I k = 1; k <= A; ++k) {
        u = fast_mul2(u,t);
        if (k%p == 0) continue;
        T = (fast_mul2(T,k) + fast_mul2(f,u))%q;
        f = fast_mul2(f,k);
    }
    I direct = fast_mul2(T,power(f,q-p-1,q));
    assert((base + W(p)*direct)%cube == b);
    assert(b%q == 0 && b/q == 16834377);
    I w = power(y,A), scale = (w-1+p)%p*power(y-1,p-2)%p;
    I a = (I(b/q) + scale*(H%p))%p, fact = 1;
    assert(a == 40762104);
    for (I i = 0; i < p; ++i) {
        if (i) {
            w = w*y%p;
            a = (i*a + fact*w)%p;
            fact = fact*i%p;
        }
        assert(a != 0);
    }
    assert(fact == p-1);
    std::cout << "third digits of exact depth two: " << p << "\n";
    // The h=2 exceptional interval contains no square with root a multiple of 6561.
    constexpr I m = 173822697;
    static_assert((m-1)*(m-1) < A*p && A*p <= m*m &&
                  m*m < (A+1)*p && (A+1)*p <= (m+1)*(m+1) && m%6561 != 0);
}

int main() {
    check_parameters();
    I a = noncontacts(), b = contacts();
    third_digit();
    std::cout << "nonsquare pairs and full rectangle for h>=3: "
              << a*p + (b+1)*6561 << " " << d*p << "\n";
}
