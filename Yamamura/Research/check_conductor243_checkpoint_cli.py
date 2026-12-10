"""Exercise the production checkpoint CLI in distinct OS processes on a toy fold."""
from math import gcd, isqrt
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def raw(n):
    assert n >= 0
    payload = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return struct.pack(">i", len(payload)) + payload


def primitive(p):
    assert prime(p) and (p - 1) % 243 == 0
    return next(r for x in range(2, p)
                if pow((r := pow(x, (p - 1) // 243, p)), 81, p) != 1)


def main():
    binary = str(Path(sys.argv[1]).resolve())
    p, q = 487, 1459
    r, s = primitive(p), primitive(q)
    modulus = p * q
    assert pow(modulus % 7, 3, 7) == 6

    def crt(x, y):
        return x + p * ((y - x) * pow(p, -1, q) % q)

    y = crt(pow(r, 81, p), pow(s, 81, q))
    # F=X-y+C*(X^3-1), so the canonical root is y modulo U.
    coeff = [-y, 1] + [0] * 241
    for i in range(240):
        c = (i * i * 137 + 17 * i + 23) % 2741 - 1370
        coeff[i] -= c
        coeff[i + 3] += c
    # Force a known nonunit in branch 1 modulo p, without changing q
    # or the affine canonical-root relation modulo Phi_3.
    val = 0
    for c in reversed(coeff):
        val = (val * r + c) % p
    delta = crt(-val * pow(pow(r, 3, p) - 1, -1, p) % p, 0)
    coeff[0] -= delta
    coeff[3] += delta
    coeff = [v % modulus + modulus for v in coeff]

    def direct(p0, r0, branch):
        value = 1
        for j in range(branch, 243, 3):
            root = pow(r0, j, p0)
            ev = 0
            for c in reversed(coeff):
                ev = (ev * root + c) % p0
            value = value * ev % p0
        return value

    with tempfile.TemporaryDirectory(prefix="yam243-process-") as work:
        work = Path(work)
        u, f = work / "U", work / "FOLD"
        u.write_bytes(raw(modulus))
        content = b"YAMARAM 26040609 243\n" + b"".join(map(raw, coeff))
        f.write_bytes(content)

        def replay(branch, journal, steps, lanes, fast=False):
            cmd = [binary, str(u), str(f), str(branch), str(lanes)]
            if fast:
                cmd += ["--fast"]
            cmd += ["--journal", str(journal), "--steps", str(steps)]
            return subprocess.run(cmd, cwd=work, check=False,
                                  text=True, capture_output=True)

        expect = re.compile(r"full conductor 243 branch (\d+) gcd_bits=(\d+) (UNIT|NONUNIT)")
        for branch in (1, 2):
            split, full = work / f"split{branch}", work / f"full{branch}"
            for i in range(16):
                if i == 7:
                    # Changing the raw representation by a multiple of U
                    # preserves canonical y but must invalidate the journal.
                    f.write_bytes(b"YAMARAM 26040609 243\n" +
                                  raw(coeff[0] + modulus) + b"".join(map(raw, coeff[1:])))
                    bad = replay(branch, split, 1, 7)
                    assert bad.returncode != 0 and "journal input or branch mismatch" in bad.stderr
                    f.write_bytes(content)
                result = replay(branch, split, 1, i % 9 + 1, i % 2 == 1)
                assert result.returncode == 0, (result.stdout, result.stderr)
                assert ("INCOMPLETE" in result.stdout) == (i < 15)
                if i < 15:
                    assert expect.search(result.stdout) is None
            value = crt(direct(p, r, branch), direct(q, s, branch))
            g = gcd(value, modulus)
            if branch == 1:
                assert g == p
            assert expect.search(result.stdout).groups() == (
                str(branch), str(g.bit_length()), "UNIT" if g == 1 else "NONUNIT"
            )
            one = replay(branch, full, 16, 9)
            assert one.returncode == 0 and expect.search(one.stdout).group() == expect.search(result.stdout).group()
            assert split.read_bytes() == full.read_bytes()
            # Same input digest but the other branch must not use this journal.
            bad = replay(3 - branch, split, 1, 7)
            assert bad.returncode != 0 and "journal input or branch mismatch" in bad.stderr
            print(f"branch {branch}: 16 fresh processes match one-shot and independent roots; gcd={g}")
    print("Production CLI rejected two changed-fold and two wrong-branch attempts.")


if __name__ == "__main__":
    main()
