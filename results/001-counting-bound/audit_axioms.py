#!/usr/bin/env python3
"""Check the transitive axioms reported by Lean for Audit.lean."""

from pathlib import Path
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parent


def main():
    audit_source = (ROOT / "Audit.lean").read_text()
    roots = re.findall(r"^#print axioms (\S+)$", audit_source, re.MULTILINE)
    if not roots or len(set(roots)) != len(roots):
        sys.exit("Audit.lean must list a nonempty set of unique declarations")

    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
        text=True,
    )
    print(result.stdout, end="")
    if result.returncode:
        sys.exit(result.returncode)

    reports = re.compile(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        re.MULTILINE,
    )
    findings = reports.findall(result.stdout)
    if [root for root, _ in findings] != roots or reports.sub("", result.stdout).strip():
        sys.exit("Unexpected or missing Lean axiom output")

    for root, axioms in findings:
        used = {name.strip() for name in axioms.split(",")} if axioms else set()
        if used - ALLOWED:
            sys.exit(f"{root} uses unexpected axioms: {', '.join(sorted(used - ALLOWED))}")

    print(f"Axiom audit passed for {len(findings)} declarations.")


if __name__ == "__main__":
    main()
