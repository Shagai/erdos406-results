# Additional tests of the local bounds

These checks approach the same finite problem from two directions. They were developed with access to the original results. All offsets in the [nine boundary examples](logs/boundary-powers.tsv) are in the exponents of two. Read the large values as integers. The last three columns give the next digits after translating the group by zero, one and two periods.

## First hits

The [direct search](checks/prefix.rs) builds individual first words from the units digit, without period grouping. At each width, both a 0 and a 1 are tried. For every surviving positive shift, divide the sum of the carry and the chosen digit times the multiplier by three. The remainder is the product digit and the quotient is the next carry. The modulus through 63 digits fits in unsigned 128-bit arithmetic.

The small run reproduces the joint stopping rule in [Ullberg’s Theorem 6](https://aixiv.online/pdf/2612.01791v3#page=6). Every four-hit prefix is visited. At 63 digits the number of such prefixes is zero, but 209,121 triples still violate the gap rule. The [comparison](checks/prefix_compare.py) continues those triples to extinction at 165. Its medium run keeps only count violations and continues them to 85. See the [complete readback](logs/prefix.txt).

## Last hits

The [reverse search](checks/backwards.rs) instead starts with the last hit. Put $P=3^{14}$. Choose $p_0$ in the first period so that the last unit $v$ is congruent to $4^{-p_0}$ modulo $3^{15}$. Then $y=v4^{p_0}$ is 1 modulo $3^{15}$. Every earlier hit in the group is $y4^{-p}$ at a position between $p_0$ and $p_0+P$. Two full periods suffice.

The initial list of allowed positions repeats after $P$ steps, with exactly $2^{14}$ entries per period. A group fits if and only if its endpoints differ by at most $2^{14}$ in the **original** sorted indices. Equality is allowed. Later filtering preserves these indices. The traversal tries every one of the 729 initial labels at depth 21 and every possible next digit of each live label. Initial products are below $3^{78}<2^{128}$ and subsequent digit sums below $3^{37}<2^{64}$.

The [readback](checks/backwards_compare.py) recomputes the hits of each final label using inverse powers and tests the actual time differences. Since any six-hit group would be covered from its last hit, the absence of six rules out a hidden extra hit for a cropped five-hit list. [The reverse data](logs/backwards.tsv) contain 741 records. Of the 620 distinct starts, 499 appear once and 121 twice. All starts and offsets agree at each width from 57 to 63. See [small tests](logs/backwards-tests.txt) and [comparison](logs/backwards-comparison.txt).

## Reproduce

Run from this directory with Python 3.10+ and a recent stable Rust compiler. The new data go to a temporary directory. The commands compare them with the saved files. Progress on standard error need not be identical.

```sh
set -eu
ref="$PWD"
src="$(cd .. && pwd)"
out=$(mktemp -d)
cp -R checks "$out/"
cd "$out"
mkdir logs
rustc -O -C overflow-checks=yes checks/prefix.rs -o prefix
./prefix 50000 63 gap > small 2> smallcounts
./prefix 250000 63 count > medium 2> mediumcounts
python3 -B checks/prefix_compare.py "$out" "$src" > logs/prefix.txt
rustc -O -C overflow-checks=yes checks/backwards.rs -o backwards
python3 -B checks/backwards_compare.py "$out/backwards" "$src" controls > logs/backwards-tests.txt
./backwards 15 21 57 5 4 > logs/backwards.tsv
python3 -B checks/backwards_compare.py "$out/backwards" "$src" full > logs/backwards-comparison.txt
python3 -B checks/identities.py "$src" > logs/identities.txt
diff -qr "$ref/logs" logs
```

The [identity checks](logs/identities.txt) stress both product formulas. The boundary table verifies the listed examples separately. Checking only saved leaves cannot establish their completeness.
