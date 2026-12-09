"""Generate exact second-band certificates for odd roots 7 through 6001 (Python 3)."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
from time import perf_counter

MAX_ROOT = 6001
CHUNK = 64
SHARD_SIZE = 512


def scan():
    limit = MAX_ROOT**2 // 2 + 1
    # Odd-only primality sieve. The chosen prime is also checked independently
    # by trial division, and Lean checks primality again with factorial gcds.
    composite = bytearray((limit + 1) // 2)
    composite[0] = 1
    for i in range(3, isqrt(limit) + 1, 2):
        if not composite[i//2]:
            start = i*i//2
            composite[start::i] = b"\x01" * (1 + (len(composite)-1-start)//i)
    witnesses, attempts, quarter = [], 0, 0
    for s in range(7, MAX_ROOT + 1, 2):
        n = s*s
        dyadic = 1 << (n.bit_length() - 1)
        quarter += 3*dyadic <= 2*n and 4*n < 7*dyadic
        for p in range((n//3 + 1) | 1, (n+1)//2, 2):
            if composite[p//2]:
                continue
            attempts += 1
            a = 3*n*(pow(2,n,p)+1) % p
            if pow(a, p//2, p) == p-1:
                assert p>=5 and 2*p<n<3*p and n<p*p
                assert all(p % k for k in range(2, isqrt(p)+1))
                witnesses.append(p)
                break
        else:
            raise AssertionError(("no witness",s,n))
    assert len(witnesses) == 2998 and max(witnesses) == 12004051
    print(f"roots={len(witnesses)} hard_quarter_roots={quarter} prime_trials={attempts} max_prime={max(witnesses)}")
    return witnesses


def generate(ws, dest):
    dest.mkdir(parents=True, exist_ok=True)
    shards = []
    for i, lo in enumerate(range(0, len(ws), SHARD_SIZE)):
        hi = min(lo+SHARD_SIZE, len(ws))
        filename = f"OddSquareBandTwoData{i}"
        shards.append(filename)
        lines = ["module", "", "public import Yamamura.Research.OddSquareBandTwoPrefix", "",
                 "@[expose] public section", "",
                 "namespace Yamamura.Research.OddSquareBandTwoPrefix", ""]
        names = []
        for start in range(lo,hi,CHUNK):
            end = min(start+CHUNK,hi)
            name = f"rows_{start}"
            names.append(name)
            lines += ["set_option maxRecDepth 20000 in","set_option maxHeartbeats 0 in",
                      f"private theorem {name} : SquareBandWitnesses {start} {end} :=",
                      f"  certifyTable {start} {end} ["]
            for j in range(start,end,12):
                lines += ["    " + ", ".join(map(str,ws[j:min(j+12,end)])) + ("," if j+12<end else "")]
            lines += ["  ] (by decide) (by decide +kernel)", ""]
        body = names[-1]
        for name in reversed(names[:-1]):
            body = f"combine {name} ({body})"
        lines += [f"theorem shard{i} : SquareBandWitnesses {lo} {hi} :=", "  "+body, "",
                  "end Yamamura.Research.OddSquareBandTwoPrefix",""]
        (dest/(filename + ".lean")).write_text("\n".join(lines), encoding="utf-8")
    lines = ["module",""] + [f"public import Yamamura.Research.{name}" for name in shards]
    lines += ["","@[expose] public section","","namespace Yamamura.Research.OddSquareBandTwoPrefix",""]
    body = f"shard{len(shards)-1}"
    for i in range(len(shards)-2,-1,-1):
        body = f"combine shard{i} ({body})"
    lines += ["theorem certifiedPrefix : SquareBandWitnesses 0 2998 :=", "  "+body, "",
              "theorem exists_band_two (s : ℕ) (hs : Odd s) (hlo : 7 ≤ s) (hhi : s ≤ 6001) :",
              "    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ 2*p < s^2 ∧ s^2 < 3*p ∧ s^2 < p^2 ∧",
              "      ¬ IsSquare ((3*s^2*(2^(s^2)+1) : ℕ) : ZMod p) := by",
              "  obtain ⟨t,ht⟩ := hs",
              "  let i := (s-7)/2",
              "  have hi : s = 2*i+7 := by dsimp [i]; omega",
              "  have hr : i < 2998 := by omega",
              "  have h := certifiedPrefix i (by omega) hr",
              "  rw [← hi] at h",
              "  exact h", "", "end Yamamura.Research.OddSquareBandTwoPrefix", ""]
    (dest/"OddSquareBandTwoAll.lean").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    start = perf_counter()
    ws = scan()
    if args.output:
        generate(ws,args.output)
    print(f"{perf_counter()-start:.2f}s")
