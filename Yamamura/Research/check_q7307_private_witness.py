"""Replay the actual fully split private witness with deterministic prime checks."""
from math import isqrt
from subprocess import run
import sys

q, p = 7307, 20395839119
n = q*q
r, x, a = 8429558820, 4951315952, 14649235
lift, digit = 195613468741047428870, 8331716090


def prime_trial(t):
    return t >= 2 and (t == 2 or
        (t & 1 and all(t % j for j in range(3, isqrt(t)+1, 2))))


def output(args):
    return run([str(t) for t in args], check=True,
               capture_output=True, text=True).stdout.splitlines()


assert prime_trial(q) and prime_trial(p) and p == 382*n+1
assert pow(r,n,p) == pow(x,n,p) == 1
assert pow(r,q,p) != 1 and pow(x,q,p) != 1 and pow(r,a,p) == x
assert pow(x,p,p*p) == lift and pow(lift,n,p*p) == 1
assert lift == x + p*9590851722 and 0 < digit < p
roots = output([sys.argv[1], q, p, r])
assert [t for t in roots if t.startswith("root ")] == [
    f"root {x} index {a} order {n}"]
check = output([sys.argv[2], n, p, x])
assert check == [f"lift ({x},9590851722) check (1,0)",
                 f"direct (0,{digit})", f"horner (0,{digit})"]
print(f"n={n}; prime={p}; sole stationary contact={x}; "
      f"lift={lift}; F(lift) mod p²={p*digit}; valuation=1")
