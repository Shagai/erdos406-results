"""Cross-check the exact submitted data using the independent signed-carry graph."""
import ast
import collections
import hashlib
from math import gcd
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
Q = 16384
T = ROOT / "lean/BinomialDescent/Table.lean"
G = ROOT / "checks/generate.py"
F = HERE / "independent.py"


def digest(x):
    return hashlib.sha256(x).hexdigest()


if not __debug__:
    raise RuntimeError("Run this checker without -O")

assert digest(F.read_bytes()) == "1f67f631ab81594dc61c4f37134943e423cb99cb748a92a66ee7159d03702f98"
sys.path.insert(0, str(HERE))
from independent import transitions, block


def backward(q, m):
    # Inverse of the signed-carry recurrence, with the strict invariant.
    todo = [0]
    seen = set(todo)
    while todo:
        c = todo.pop()
        for b in (0, -m, q - m):
            d = 3 * c - b
            if -m < 2*d < q - m and d not in seen:
                seen.add(d)
                todo.append(d)
    return seen


def check(i, kind, data):
    g = gcd(i, Q)
    q, m = Q // g, i // g
    rev, n = transitions(q, m)
    z = lambda c: i + 2 * g * c
    reachable = {z(c) for edges in rev.values() for c, _ in edges} | {z(c) for c in rev}
    assert len(reachable) == n and min(reachable) > 0 and max(reachable) < Q
    value, length = block(rev)
    if kind == "up" or kind == "down":
        expected = reachable if kind == "up" else {z(c) for c in backward(q, m)}
        assert not value and set(data) == expected and len(data) == len(expected)
        return
    assert kind == "block" and value and length
    factor, odd, dead, live = data
    assert factor == value and odd == value // (value & -value)
    expected = {i: 0}
    # Reverse graph of states on positive cycles gives the stored remainders.
    c, w = 0, 0
    for pos in range(length):
        [(c, digit)] = [pair for pair in rev[c] if pair != (0, 0)]
        w = 3*w + digit
        if pos + 1 < length:
            expected[z(c)] = w
    assert c == 0 and w == value
    assert len(live) == length and dict(live) == expected
    assert len(dead) + length == n and set(dead) == reachable.difference(expected)
    print("block", i, "reduced", m, q, "positive length", length, "value", value,
          "odd", odd, "nonreturning", len(dead))


def parse(source):
    lines = source.splitlines()
    start = lines.index("private theorem part1 : Covered 16384 1 33 :=")
    first = []
    seen = {}
    for i in range(1, Q // 2 + 1, 32):
        first.append(i)
        assert lines[start] == f"private theorem part{i} : Covered {Q} {i} {i+32} :="
        assert lines[start+1] == f"  run_sound {Q} {i} {i+32} ["
        for t in range(32):
            row = lines[start+2+t]
            assert row.endswith(",") == (t < 31)
            kind, desc = row.strip().removesuffix(",").split(" ", 1)
            assert kind in (".up", ".down", ".block")
            if kind == ".block":
                assert desc.startswith("⟨") and desc.endswith("⟩")
                desc = "(" + desc[1:-1] + ")"
            seen[i + t] = (kind[1:], ast.literal_eval(desc))
        assert lines[start+34:start+36] == ["  ] (by decide)", ""]
        start += 36
    assert lines[start] == "theorem covered14 : Covered 16384 1 8193 :="
    suffix = " ".join(lines[start+1:])
    assert [int(s) for s in re.findall(r"part(\d+)", suffix)] == first
    assert suffix.count(".join") == 255
    assert list(seen) == list(range(1, Q // 2 + 1))
    return seen


def main():
    raw = T.read_bytes()
    assert digest(raw) == "30d75aabb08161723d32778b1196319a9741a0afb8885a7af5db308f4837fd28"
    assert digest(G.read_bytes()) == "18c51de98f8394860de6de8a5ab33b358ee12e8403fe841d4f4af5da46630521"
    print("input", digest(raw), "generator", digest(G.read_bytes()))
    seen = parse(raw.decode())
    for i, (kind, data) in seen.items():
        check(i, kind, data)
    print("verified 256 consecutive intervals, 255 joins", sorted(collections.Counter(k for k, _ in seen.values()).items()))
    for i, k, d in [(1, "up", [1, 10923]), (39, "down", [39]), (4096, "up", [4096,12288]),
                    (4096, "block", (4, 1, [], [(4096,0),(12288,0)])),
                    (4096, "block", (4, 1, [4096], [(4096,0),(12288,1)])),
                    (8192, "up", [4096])]:
        try:
            check(i, k, d)
        except AssertionError:
            continue
        raise AssertionError("malformed row escaped")
    print("rejected six corrupted records")
    # Generator output is compared only after the independent checks.
    run = subprocess.run([sys.executable, "-I", "-B", G], capture_output=True)
    assert run.returncode == 0 and not run.stderr and run.stdout == raw
    print("regenerated table byte-identical", len(raw), digest(run.stdout))


if __name__ == "__main__":
    main()
