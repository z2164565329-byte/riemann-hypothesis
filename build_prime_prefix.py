#!/usr/bin/env python3
"""Build the short-interval and decimal-prefix theorems with the pinned RH release.

Use the command in VERIFY-PREFIX.md. The input is a checkout of Tau Ceti at
the revision in cramer-deps.json. No source in the checkout is modified.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "build" / "cramer"
CHECKS = (
    "riemannHypothesis",
    "TauCeti.LFunctions.hasSum_zetaZeroMult_div_mul_one_sub",
    "TauCeti.sqrt_div_log_lt_primeCounting_sub_of_riemannHypothesis",
    "primesInShortInterval",
    "primeAbove",
    "primeGap",
    "primeBelow",
    "dudek",
    "primePrefix",
    "primePrefixPowTen",
    "primePrefix100",
)


def main():
    if len(sys.argv) != 2 or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Usage: lake env python3 build_prime_prefix.py path/to/TauCeti")
    source = Path(sys.argv[1]).resolve()
    subprocess.run([sys.executable, "build_cramer.py", source], cwd=ROOT, check=True)
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD), *paths]))
    lean = ["lean", "--tstack=400000", "-j1", "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"]
    for name in ("PrimeWindow", "PrimePrefix"):
        print(f"Compiling {name}.lean", flush=True)
        subprocess.run([*lean, "-o", BUILD / (name + ".olean"), name + ".lean"],
                       env=env, cwd=ROOT, check=True)
    print("Reading the proof bodies for all named results.", flush=True)
    result = subprocess.run([*lean, "VerifyPrefix.lean"], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE)
    report = result.stdout.decode("utf-8")
    print(report, flush=True)
    result.check_returncode()
    for theorem in CHECKS:
        pattern = re.escape(theorem) + r"'? depends on axioms:\s*\[([^\]]*)\]"
        dep = re.search(pattern, report)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if not dep or {x.strip() for x in dep[1].split(",")} != allowed:
            raise RuntimeError(f"Check the axiom report for {theorem}")
    print(f"All {len(CHECKS)} checks passed.")


if __name__ == "__main__":
    main()
