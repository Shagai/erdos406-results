#!/usr/bin/env python3
"""Offline checks. The default is a full replay of both independent C++ programs."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from src import certificate, check_witnesses, check_boundary
from tests import controls

ROOT=Path(__file__).resolve().parent
DATA=ROOT/"certificates"


def compare(contents, path):
    if contents != path.read_bytes():
        raise ValueError(f"mismatch: {path.relative_to(ROOT)}")


def manifest():
    inventory = [p for folder in ["src","tests","certificates"]
                 for p in (ROOT/folder).rglob("*")
                 if p.is_file() and p.suffix in {".cpp",".py",".tsv",".txt"}]
    inventory.append(ROOT/"verify.py")
    actual = "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                     for p in sorted(inventory))
    compare(actual.encode("ascii"),ROOT/"SHA256SUMS")
    print(f"PASS  {len(inventory)} source, test and evidence hashes", flush=True)


def build(dest, sanitize):
    programs={}
    for method, source in [("units","frontier"),("exponents","exponents")]:
        exe=dest/source
        options=["-O3"] if not sanitize else [
            "-O1","-g","-fsanitize=address,undefined","-fno-sanitize-recover=all",
            "-fno-omit-frame-pointer"]
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-pthread",
                        "-Wall","-Wextra","-Wpedantic","-Werror",*options,
                        str(ROOT/"src"/(source+".cpp")),"-o",str(exe)],check=True)
        programs[method]=exe
    return programs


def replay(args, dest):
    programs = build(dest,args.sanitize)
    controls.run(programs["units"],programs["exponents"])
    if args.controls:
        return
    for method, exe in programs.items():
        if args.method not in ("both",method):
            continue
        for name, parameters in certificate.CASES.items():
            extra = [certificate.H] if method=="units" else []
            print(f"Running {method}/{name} with {args.jobs} threads",flush=True)
            output = subprocess.check_output([str(exe), *map(str,parameters), str(certificate.D),
                                              *map(str,extra), str(args.jobs)])
            compare(output,DATA/method/(name+".txt"))
            print(f"PASS  byte-for-byte {method}/{name}",flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true",help="check saved evidence only, no C++")
    mode.add_argument("--controls",action="store_true",help="quick checks plus small exhaustive tests")
    mode.add_argument("--method",choices=["units","exponents","both"],default="both",
                      help="full C++ replay method (default both)")
    parser.add_argument("--jobs",type=int,choices=range(1,17),default=2,metavar="1..16")
    parser.add_argument("--sanitize",action="store_true",help="use ASan and UBSan when compiling")
    args=parser.parse_args()
    if args.quick and args.sanitize:
        parser.error("--quick does not run any compiled code")
    manifest()
    controls.mutations()
    check_witnesses.verify(DATA/"witnesses.tsv")
    check_boundary.verify(DATA/"boundary.tsv")
    for name, text in certificate.derive(DATA).items():
        compare(text.encode("ascii"),DATA/name)
    print("PASS  census arithmetic, root bijection, complete label comparison and Python tail",
          flush=True)
    if not args.quick:
        with tempfile.TemporaryDirectory() as work:
            replay(args,Path(work))
    if args.quick or args.controls:
        print("PARTIAL CHECK ONLY. The depth-57 searches were not regenerated.")
    else:
        print(f"PASS  full upper-bound replay ({args.method}) and explicit lower bounds")


if __name__=="__main__":
    main()
