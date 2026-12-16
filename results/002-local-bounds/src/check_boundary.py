"""Check every final obstruction by direct modular arithmetic, including all three lifts."""
from csv import DictReader
from pathlib import Path
import sys


def verify(path):
    expected = {(50002,62):2, (250002,84):1, (9565940,62):6}
    seen = set()
    with path.open(encoding="ascii") as f:
        for row in DictReader(f,delimiter="\t"):
            size, d, x = (int(row[k]) for k in ("interval","depth","first_unit"))
            steps = list(map(int,row["half_offsets"].split(",")))
            p = 3**d
            key = (size,d,x)
            if (key in seen or not 0<x<p or x%3!=1 or steps!=sorted(set(steps))
                    or steps[0]!=0 or 2*steps[-1]>=size or len(steps)!=(5 if size==9565940 else 4)):
                raise ValueError("bad boundary configuration")
            seen.add(key)
            expected[size,d]-=1
            for j in (0,1,2):
                products = [(x+j*p)*pow(4,t,3*p)%(3*p) for t in steps]
                for v in products:
                    for i in range(d):
                        if (v//3**i)%3==2:
                            raise ValueError("invalid low digit")
                high = "".join(str(v//p) for v in products)
                if "2" not in high or (j==0 and high!=row["carry_digits"]):
                    raise ValueError("configuration survives or wrong carry")
    if any(expected.values()):
        raise ValueError("wrong number of boundary cases")
    print(f"PASS  all three lifts of each of the {len(seen)} listed boundary configurations")


if __name__ == "__main__":
    source=Path(__file__).resolve().parents[1]/"certificates"/"boundary.tsv"
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else source)
    print("Completeness of this list requires the exhaustive search in verify.py.")
