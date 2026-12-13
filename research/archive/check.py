"""Validate the historical catalogue independently of today's open PRs."""
import argparse
import csv
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
TAG = "research-snapshot-20261213"


def rows(name):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=HERE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", action="store_true", help="also verify the fetched archive tag")
    args = parser.parse_args()
    branches = rows("branches.tsv")
    data = rows("inventory.tsv")
    numbers = set(range(2, 870))
    check(len(branches) == len({b["branch"] for b in branches}) == 873, "branches")
    tips = {int(b["pr"]): b for b in branches if b["pr"] != "-"}
    check(len([b for b in branches if b["pr"] != "-"]) == len(numbers) and set(tips) == numbers, "tips")
    records = {int(r["pr"]): r for r in data}
    check(len(data) == 867 and set(records) == numbers - {728}, "research PRs")
    indexed = set()
    names = {b["branch"] for b in branches}
    guide = (HERE / "README.md").read_text(encoding="utf-8")
    for path in (HERE / "prs").glob("*.md"):
        check(f"](prs/{path.name})" in guide, f"missing archive link to {path.name}")
        page = path.read_text(encoding="utf-8")
        check("](../../README.md)" in page and "](../README.md)" in page,
              f"missing return links from {path.name}")
        for line in page.splitlines():
            if not line.startswith("| [#"):
                continue
            n = int(re.match(r"\| \[#(\d+)\]", line)[1])
            row = records[n]
            check(n not in indexed and row["topic"] == path.stem, f"topic #{n}")
            indexed.add(n)
            check(f"/pull/{n})" in line and f"/tree/{tips[n]['commit']})" in line, f"links #{n}")
            check(row["category"] in line and row["base"] in names, f"metadata #{n}")
            if row["run"]:
                check(f"/runs/{row['run']})" in line, f"CI #{n}")
            else:
                check(row["base"] != "main" and "対象外" in line, f"missing CI #{n}")
    check(indexed == set(records), "coverage")
    if args.git:
        check(git("show", f"{TAG}:branches.tsv").replace(b"\t\t\n", b"\t-\t-\n") == (HERE / "branches.tsv").read_bytes(), "manifest")
        reachable = set(git("rev-list", TAG).decode().splitlines())
        for b in branches:
            check(b["commit"] in reachable, b["branch"])
            if b["pr"] != "-":
                check(b["pull_ref"] in reachable, b["pr"])
    print(f"OK: {len(indexed)} research PRs, {len(branches)} branches, archive replay={args.git}")


if __name__ == "__main__":
    main()
