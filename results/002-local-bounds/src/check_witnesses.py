"""Small independent lower-bound checker. No compiler, imports from the proof or network."""
from pathlib import Path
import csv
import sys


def ternary(x, width):
    out = ""
    for _ in range(width):
        x, a = divmod(x, 3)
        out = str(a) + out
    return out


def verify(path):
    expected = {(50002,62):4, (250002,84):4, (250002,85):3,
                (9565940,62):5, (9565940,101):4}
    with path.open(encoding="ascii") as file:
        rows = csv.reader(file, delimiter="\t")
        if next(rows, []) != ["interval","digits","first_exponent","exponent_offsets","next_digits"]:
            raise ValueError("wrong header")
        for row in rows:
            span, depth, first = map(int, row[:3])
            needed = expected.pop((span,depth))
            offsets = list(map(int, row[3].split(",")))
            if not (first >= 0 and len(offsets)==needed and offsets==sorted(set(offsets))
                    and offsets[0]==0 and offsets[-1]<span and len(row)==5):
                raise ValueError("invalid list of exponents")
            words = [ternary(pow(2, first+j, 3**(depth+1)), depth+1) for j in offsets]
            if any("2" in w[1:] for w in words):
                raise ValueError("forbidden digit in witness")
            if "".join(w[0] for w in words) != row[4]:
                raise ValueError("wrong next digits")
            print(f"{span:>9,} consecutive exponents, {depth:3d} digits: {needed} explicit hits")
    if expected:
        raise ValueError("missing examples")


if __name__ == "__main__":
    source = Path(__file__).resolve().parents[1]/"certificates"/"witnesses.tsv"
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else source)
    print("Lower bounds only. Use verify.py to check the upper bounds.")
