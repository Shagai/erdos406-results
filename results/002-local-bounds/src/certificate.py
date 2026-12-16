"""Validate the two depth-57 traversals, then lift their survivors exactly in Python."""
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
CASES = {"short": (12, 125000, 4), "long": (15, 3**14, 5)}
D, H = 19, 57
SQUARE = 573430223650471953243665333486325694175271903355


def check(test, error):
    if not test:
        raise ValueError(error)


def clean(n):
    while n:
        n, digit = divmod(n, 3)
        if digit == 2:
            return False
    return True


def rows(text, kind, k, b, target, d, h, anchor_count):
    """Parse a complete ordered transcript. Each root counts viable labels by depth."""
    lines = iter(text.splitlines())
    name = "parameters" if kind == "units" else "exponents"
    header = f"{name} {k} {b} {target} {d} {h}"
    if kind == "units":
        header += f" {anchor_count}"
    check(next(lines, None) == header, "incorrect search parameters")
    roots, labels = {}, set()
    R = 3**(d-k)
    for i in range(R):
        words = next(lines, "").split()
        check(len(words) == h-d+3 and words[:2] == ["root", str(i)], f"missing root {i}")
        counts = tuple(map(int, words[2:]))
        # A discarded prefix at depth t represents 3^(h-t) labels.
        seen, discarded = 1, 0
        for depth, live in enumerate(counts, d):
            check(0 <= live <= seen, f"invalid census at root {i}, depth {depth}")
            discarded += (seen-live) * 3**(h-depth)
            seen = 3*live
        check(discarded + counts[-1] == 3**(h-d), "coverage arithmetic")
        roots[i] = counts
        extensions = []
        previous = -1
        for _ in range(counts[-1]):
            words = next(lines, "").split()
            check(len(words) == 3 and words[:2] == ["leaf", str(i)], "missing leaf")
            r = int(words[-1])
            check(previous < r < 3**(h-d), "duplicate, unsorted or invalid leaf")
            labels.add(i+R*r)
            previous = r
            extensions.append(r)
        # Distinct residues of a surviving leaf force distinct live ancestors.
        # A prefix extends via low-order digits in both coordinate systems.
        if extensions:
            modulus = 1
            for depth, live in enumerate(counts, d):
                needed = len({r % modulus for r in extensions})
                check(needed <= live,
                      f"too few live ancestors at root {i}, depth {depth}")
                modulus *= 3
    check(list(lines) == ["end"], "missing end marker or trailing data")
    return roots, labels


def exponent_to_unit(j, k, h):
    """Convert the period exponent j into the unique multiplier coordinate z."""
    return (pow(4, j * 3**(k-1), 3**h)-1) // 3**k


def compare_searches(directory, name, anchors):
    k, b, target = CASES[name]
    def read(kind):
        data = (directory/kind/f"{name}.txt").read_text(encoding="ascii")
        return rows(data, kind, k, b, target, D, H, len(anchors))
    roots, labels = read("units")
    alt, other = read("exponents")
    check(roots == {exponent_to_unit(j, k, D): a for j, a in alt.items()},
          "inconsistent root censuses")
    check(labels == {exponent_to_unit(j, k, H) for j in other},
          "inconsistent sets of live labels")
    return roots, labels


def base_positions(k, bound, h):
    """An independent period walk followed by modular exponentiation."""
    period, low, high = 3**(k-1), 3**k, 3**h
    a, points = 1, []
    for p in range(period):
        if clean(a):
            points.append(p)
        a = (a*4) % low
    check(a == 1 and len(points) == 2**(k-1), "initial period")
    positions = points + [p+period for p in points if p < bound]
    return [(p, pow(4, p, high)) for p in positions]


def normalize(labels, anchors, k, b, target, h):
    """At full precision reconstruct every passing list for every supplied label."""
    mod, period = 3**h, 3**(k-1)
    result = {}
    # Look up complete eight-digit words, including leading zeros. The first
    # K digits are already checked by the anchor walk, and the multiplier
    # equals 1 modulo 3^K. Validate the full word again on every hit.
    block = 3**8
    allowed = bytes(clean(n) for n in range(block))
    base = 3**k
    for z in sorted(labels):
        multiplier = 1+3**k*z
        passing = []
        for p, a in anchors:
            x = a*multiplier % mod
            high = x//base
            while high and allowed[high%block]:
                high //= block
            if not high:
                check(clean(x), "block test")
                passing.append((p, x))
        found = False
        for i, (p, x) in enumerate(passing):
            if p >= period:
                break
            steps = tuple(t-p for t, _ in passing[i:] if t-p <= b)
            if len(steps) >= target:
                check(x not in result, "a normalized start was counted twice")
                result[x] = steps
                found = True
        check(found, f"invalid live label {z}")
    return result


def crop(frontier, b, target):
    result = {}
    for x, steps in frontier.items():
        small = tuple(t for t in steps if t <= b)
        if len(small) >= target:
            result[x] = small
    return result


def advance(frontier, depth, target):
    """Lift normalized first hits. The third digit choice fails at offset zero."""
    result = {}
    power = 3**depth
    for x, steps in frontier.items():
        check(0 < x < power and x%3 == 1 and steps[0] == 0, "bad normalization")
        for y in (x, x+power):
            good = tuple(t for t in steps if clean(y*pow(4, t, 3*power) % (3*power)))
            if len(good) >= target:
                check(y not in result, "duplicate child")
                result[y] = good
    return result


def log4(x, digits):
    """Invert 4^s mod 3^digits in the principal units, one trit at a time."""
    s = 0
    for d in range(1, digits):
        mod = 3**(d+1)
        matches = [n for n in (s, s+3**(d-1), s+2*3**(d-1)) if pow(4, n, mod) == x%mod]
        check(len(matches) == 1, "discrete log")
        s = matches[0]
    check(pow(4, s, 3**digits) == x, "log round trip")
    return s


def line(*fields):
    return "\t".join(map(str, fields))+"\n"


def derive(directory):
    """Derive all secondary certificates from both raw searches without floating point."""
    summary = line("search", "depth", "visited", "live", "discarded", "labels_discarded_at_57")
    starts = line("search", "depth", "first_unit", "offsets_in_powers_of_four")
    counts = line("interval", "depth", "minimum_hits", "viable_starts", "largest_list_if_any")
    witnesses = line("interval", "digits", "first_exponent", "exponent_offsets", "next_digits")
    boundary = line("interval", "depth", "first_unit", "half_offsets", "carry_digits")
    examples = [(250002, 85, 1, (0, 1, 4))]
    for name, (k, b, target) in CASES.items():
        anchors = base_positions(k, b, H)
        roots, labels = compare_searches(directory, name, anchors)
        visited, mass = len(roots), 0
        for depth in range(D, H+1):
            live = sum(row[depth-D] for row in roots.values())
            weight = (visited-live)*3**(H-depth)
            mass += weight
            summary += line(name, depth, visited, live, visited-live, weight)
            visited = 3*live
        check(mass+len(labels) == 3**(H-k), "incorrect total mass")
        f = normalize(labels, anchors, k, b, target, H)
        for depth in range(H, (85 if name=="short" else 63)+1):
            for x, steps in sorted(f.items()):
                starts += line(name, depth, x, ",".join(map(str, steps)))
            for span in ([25000, b] if name=="short" and depth<=63 else [b]):
                v = crop(f, span, target)
                length = 2*span+2
                largest = max(map(len, v.values()), default=0)
                counts += line(length, depth, target, len(v), largest or "-")
                stop = 85 if span==125000 else 63
                if depth == stop-1:
                    check(largest == target, f"bad boundary {length}")
                    for y, offsets in sorted(v.items()):
                        carries = "".join(str((y*pow(4,t,3**(depth+1))//3**depth)%3)
                                          for t in offsets)
                        check(set(carries)==set("012"), "a boundary set lifts")
                        boundary += line(length, depth, y, ",".join(map(str,offsets)), carries)
                    x = min(v)
                    examples.append((length, depth, x, v[x]))
                if depth == stop:
                    check(not v, f"nonempty frontier at {length}, {depth}")
                if name=="long" and depth==57:
                    check(largest==5, "six or more returns at 57")
            if f:
                f = advance(f, depth, target)
    examples.append((9565940, 101, SQUARE, (0, 1, 4379889, 4379890)))
    for length, d, x, steps in sorted(examples):
        # The unit is realized by an ordinary power, not just a multiplier.
        start = 2*log4(x, d)
        offs = tuple(2*t for t in steps)
        values = [pow(2, start+i, 3**(d+1)) for i in offs]
        check(offs[-1]<length and all(clean(a%3**d) for a in values), "bad witness")
        witnesses += line(length, d, start, ",".join(map(str,offs)),
                          "".join(str(a//3**d) for a in values))
    return {"coverage.tsv":summary, "starts.tsv":starts, "counts.tsv":counts,
            "witnesses.tsv":witnesses, "boundary.tsv":boundary}


if __name__ == "__main__":
    import sys
    if len(sys.argv)!=2:
        sys.exit("usage: python3 src/certificate.py DIRECTORY_WITH_BOTH_SEARCHES")
    dest=Path(sys.argv[1])
    for filename, text in derive(dest).items():
        with (dest/filename).open("x",encoding="ascii",newline="\n") as f:
            f.write(text)
