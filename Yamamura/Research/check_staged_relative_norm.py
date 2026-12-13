#!/usr/bin/env python3
"""Checkpoint exact relative value and first jet by orbit node and CRT channel."""
from argparse import ArgumentParser
from hashlib import file_digest
import json
from pathlib import Path
from random import Random
import resource
from tempfile import TemporaryDirectory
from time import monotonic

from flint import ctx, fmpz_poly as Z
from sympy import primitive_root
from check_packet_collision_ledger import helper


def parameters(ring, q):
    d = ring.d
    m = d // q
    if ring.factors[q] > 1:
        return 1 + m, q
    g = int(primitive_root(q))
    return 1 + m * ((g - 1) * pow(m, -1, q) % q), q - 1


def load_pair(mod, f, d):
    e, u = mod.read_record(f)
    assert d == e and len(u) == 2
    return u


def orbit_prefixes(mod, ring, q, A, cp, prune=False):
    d = ring.d
    g, h = parameters(ring, q)

    def prefix(k):
        if k == 1:
            return A
        p = cp / f"orbit-{k}.tensor"
        if p.exists():
            return load_pair(mod, p, d)
        if k % 2 or (cp / f"orbit-{k - 1}.tensor").exists():
            t = k - 1
            L, M = prefix(t), A
        else:
            t = k // 2
            L = M = prefix(t)
        stamp = monotonic()
        B = ring.mul(L, ring.conjugate(M, pow(g, t, d)))
        mod.write_record(p, d, B)
        print("orbit-prefix", k, round(monotonic()-stamp, 3),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, flush=True)
        return B

    k = h // 2
    L = prefix(k)
    raw_right = L if h == 2 * k else prefix(h - k)
    right = ring.conjugate(raw_right, pow(g, k, d))
    if prune:
        for t in range(2, h):
            if t not in (k, h - k):
                (cp / f"orbit-{t}.tensor").unlink(missing_ok=True)
    return L, right


def closing_sections(mod, ring, q, A, B, cp, max_terms=None):
    d = ring.d
    m = d // q
    low = mod.tensor(m)
    def sections(v):
        out = []
        for f in v:
            a = f.coeffs()
            out.append([low.reduce(Z(a[i::q])) for i in range(q)])
        return out

    aa, bb = sections(A), sections(B)
    channels = [(0, 0, 1)]
    if ring.factors[q] == 1:
        t = (q - 1) * pow(m, -1, q) % q
        shift = (t * m - (q - 1)) // q
        channels.append((q - 1, -shift, -1))
    product_terms = [(r, h, sign, i) for r, h, sign in channels for i in range(q)]
    state = cp / "closing-progress.tensor"
    S, k = (Z([0]), Z([0])), 0
    if state.exists():
        e, v = mod.read_record(state)
        assert e == m and len(v) == 3 and v[2].degree() <= 0
        S, k = v[:2], int(v[2][0])
        assert 0 <= k <= len(product_terms)
    end = len(product_terms) if max_terms is None else min(len(product_terms), k + max_terms)
    for l in range(k, end):
        stamp = monotonic()
        r, h, sign, i = product_terms[l]
        j = (r - i) % q
        carry = int(i + j >= q)
        term = low.mul((aa[0][i], aa[1][i]), (bb[0][j], bb[1][j]))
        S = tuple(low.reduce(z + sign * mod.rotate(v, h + carry, m))
                  for z, v in zip(S, term, strict=True))
        mod.write_record(state, m, S + (Z([l + 1]),))
        print("channel-term", l + 1, len(product_terms), round(monotonic()-stamp, 3),
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, flush=True)
    return S if end == len(product_terms) else None


def initialize(source, q, parts):
    parts.mkdir(parents=True, exist_ok=True)
    context = parts / "source.json"
    with source.open("rb") as f:
        wanted = {"tensor_sha256": file_digest(f, "sha256").hexdigest(), "prime": q,
                  "format": 1}
    if context.exists():
        assert json.loads(context.read_text()) == wanted, "checkpoint input differs"
    else:
        assert not any(parts.iterdir()), "use an empty parts directory for a new input"
        temp = context.with_suffix(".tmp")
        temp.write_text(json.dumps(wanted, sort_keys=True))
        temp.replace(context)


def tests(mod):
    r = Random(1217)
    count = 0
    for d in (9, 21, 25, 49, 77, 121):
        R = mod.tensor(d)
        for q in R.factors:
            for _ in range(5):
                v = tuple(R.reduce(Z([r.randrange(-99, 100) for _ in range(d)])) for _ in range(2))
                with TemporaryDirectory() as s:
                    cp = Path(s)
                    L, B = orbit_prefixes(mod, R, q, v, cp, prune=True)
                    assert closing_sections(mod, R, q, L, B, cp, 1) is None
                    L, B = orbit_prefixes(mod, R, q, v, cp, prune=True)
                    assert closing_sections(mod, R, q, L, B, cp) == R.descend(v, q)
                count += 1
    print(count, "exact wild/tame controls with partial closing restarts")


if __name__ == "__main__":
    p = ArgumentParser(__doc__)
    p.add_argument("tensor_helper", type=Path)
    p.add_argument("--input", type=Path)
    p.add_argument("--prime", type=int)
    p.add_argument("--parts", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--max-terms", type=int)
    p.add_argument("--threads", type=int, default=1)
    p.add_argument("--prune-prefixes", action="store_true",
                   help="remove earlier orbit nodes after both retained halves are complete")
    args = p.parse_args()
    ctx.threads = args.threads
    mod = helper(args.tensor_helper)
    if args.input is None:
        tests(mod)
    else:
        assert args.prime and args.parts and args.output
        assert args.max_terms is None or args.max_terms >= 0
        initialize(args.input, args.prime, args.parts)
        d, A = mod.read_record(args.input)
        R = mod.tensor(d)
        assert args.prime in R.factors and len(A) == 2
        L, B = orbit_prefixes(mod, R, args.prime, A, args.parts, args.prune_prefixes)
        del A
        S = closing_sections(mod, R, args.prime, L, B, args.parts, args.max_terms)
        if S is not None:
            mod.write_record(args.output, d // args.prime, S)
        else:
            print("Partial state saved; no output packet yet.", flush=True)
