"""Generate and independently verify first-band witness offsets for n<2^17, n=1 mod 4."""
import argparse
from math import isqrt
from pathlib import Path

N = 1 << 17
CHUNK = 128
SHARDS = 8


def offsets():
    prime = bytearray(b"\x01") * N
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(N - 1) + 1):
        if prime[p]:
            prime[p * p:N:p] = b"\0" * (1 + (N - 1 - p * p) // p)
    ws, count, worst, maxp = [], 0, (0, 0, 0), 0
    for n in range(1, N, 4):
        if prime[n]:
            ws.append(0)
            continue
        if isqrt(n)**2 == n:
            ws.append(1000 + isqrt(n))
            continue
        for p in range(n//2 + 1, n):
            if prime[p] and pow(n, p//2, p) == p - 1:
                # Independent primality by trial division, and a direct Euler check.
                assert all(p % j for j in range(2, isqrt(p) + 1))
                assert 2 < p and n < 2*p and p < n
                w = p - n//2
                ws.append(w)
                count += 1
                worst = max(worst, (w, n, p))
                maxp = max(maxp, p)
                break
        else:
            raise AssertionError(("miss", n))
    assert len(ws) == N//4
    assert count == 26493 and worst == (161, 120665, 60493) and maxp == 65563
    print(f"{count} composite nonsquares, max prime {maxp}, worst {worst}")
    return ws


def emit(ws, dest, sample):
    dest.mkdir(parents=True, exist_ok=True)
    if sample:
        shards, per = 1, CHUNK
    else:
        shards, per = SHARDS, len(ws)//SHARDS
    for s in range(shards):
        first = s*per
        lines = ["module", "", "public import Yamamura.Research.FiniteFirstBandWitness", "",
                 "@[expose] public section", "",
                 "namespace Yamamura.Research.FiniteFirstBandWitness", ""]
        chunks = []
        for a in range(first, first+per, CHUNK):
            b = a+CHUNK
            name = f"chunk_{a}"
            chunks.append(name)
            lines += [
              "set_option maxRecDepth 10000 in",
              "set_option maxHeartbeats 0 in",
              f"private theorem {name} : WitnessBound {a} {b} :=",
              f"  certifyList {a} {b} [",
            ]
            for j in range(a, b, 24):
                xs = ws[j:min(j+24,b)]
                lines += ["    " + ", ".join(map(str,xs)) + ("," if j+24<b else "")]
            lines += ["  ] (by decide) (by decide +kernel)", ""]
        proof = chunks[-1]
        for c in reversed(chunks[:-1]):
            proof = f"combine {c} ({proof})"
        lines += [f"theorem shard{s} : WitnessBound {first} {first+per} :=", "  " + proof, "",
                  "end Yamamura.Research.FiniteFirstBandWitness", ""]
        (dest / f"FiniteFirstBandData{s}.lean").write_text("\n".join(lines), encoding="utf-8")
    if not sample:
        lines = ["module",""] + [f"public import Yamamura.Research.FiniteFirstBandData{s}" for s in range(SHARDS)]
        lines += ["", "@[expose] public section", "", "namespace Yamamura.Research.FiniteFirstBandWitness", ""]
        proof = f"shard{SHARDS-1}"
        for j in range(SHARDS-2,-1,-1):
            proof = f"combine shard{j} ({proof})"
        lines += ["theorem allFinite : WitnessBound 0 32768 :=", "  " + proof, "",
                  "theorem exists_below_cutoff {n : ℕ} (h : n < 131072) (h4 : n % 4 = 1)",
                  "    (hnp : ¬ n.Prime) (hns : ¬ IsSquare n) :",
                  "    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p < n ∧ ¬ IsSquare (n : ZMod p) := by",
                  "  have he : n = 4*(n/4)+1 := by omega",
                  "  have hBound : n/4 < 32768 := by omega",
                  "  have hh := allFinite (n/4) (by omega) hBound",
                  "  rw [← he] at hh",
                  "  exact hh hnp hns", "",
                  "end Yamamura.Research.FiniteFirstBandWitness", ""]
        (dest / "FiniteFirstBandAll.lean").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args()
    ws = offsets()
    if args.output:
        emit(ws,args.output,args.sample)
