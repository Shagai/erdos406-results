# How to verify the local bounds

The statement and proof are in [the paper](paper.pdf). This guide identifies the finite calculations and explains what can be checked from the saved data. All arithmetic relevant to the bounds uses integers.

## Lean supplement

The [Lean guide](lean/README.md) gives the proof status of each row, build instructions and axiom reports. The [transcript comparison](lean/records/Certificates/Recorded.lean) checks the arithmetic of the saved history files separately from the search proofs. The original numerical verification below is self-contained. The C++ and Python executables are outside the Lean proof.

## 1. Choose the check

Run from the directory containing this guide with Python 3.10 or later. Full verification needs a C++17 compiler with threads and `__uint128_t`, such as Apple Clang or GCC on a supported 64-bit target. Set `CXX` to the compiler executable if `c++` is unsuitable. No additional libraries, network access, private data, Lean installation or PDF tools are needed for verification.

| Command | What it checks | What it leaves untested |
|---|---|---|
| `python3 src/check_witnesses.py` | Direct powers of 2 for all five witness lists | Upper bounds |
| `python3 src/check_boundary.py` | All digits and all three lifts of each of nine boundary cases | Whether the list is complete |
| `python3 verify.py --quick` | Hashes, both saved searches, coordinate conversion, rebuilding the full lists at 57, subsequent digits, witnesses and obstruction checks | Regeneration of the depth-57 search |
| `python3 verify.py --controls --sanitize` | Quick checks plus sanitized C++ tests against complete small periods | Production-size C++ runs |
| `python3 -B -m unittest discover -v` | Five mutations of temporary data and synthetic ancestor-count tests | Exhaustiveness |
| `python3 verify.py --method units --jobs 4` | Full first traversal, controls and the Python checks | Rerunning the second C++ program |
| `python3 verify.py --method exponents --jobs 4` | Full second traversal, controls and the Python checks | Rerunning the first C++ program |
| **`python3 verify.py --jobs 4`** | **Both full traversals and the Python checks** | External review and formal verification |

The default is the full replay with two threads. Choose 1 to 16 threads. Each executable parallelizes disjoint root classes, then writes in increasing root order. The two executables run successively. Temporary builds use the system temporary directory. A failed check exits nonzero. Success of the full command ends with `PASS  full upper-bound replay (both) and explicit lower bounds`. The short and long searches have quite different costs. Allow several minutes on a modern multicore desktop, longer on slower hardware. The raw proof data fit in about 1 MB.

The optional manual GitHub workflow runs the full replay. The local check does not use GitHub. Hosted execution has not been tested for this review draft.

## 2. What is being counted

For an interval of length $W$, take $B=\lfloor(W-1)/2\rfloor$. A nonzero 3-adic multiplier must be divided by the full power of 3 it contains before applying the suffix test. All passing powers have one parity. Translate the first to offset zero and divide exponent differences by two. Thus an offset $t$ now multiplies the starting unit by $4^t$. Keep $t=B$.

The search asks if a group of at least $c$ positions fits in that inclusive span. Set $P=3^{K-1}$ and use the following inputs.

| Run | $K$ | $P$ | $B$ | $c$ | Depth-19 roots | Eligible positions at width $K$ in $[0,P+B)$ |
|---|---:|---:|---:|---:|---:|---:|
| short | 12 | 177,147 | 125,000 | 4 | 2,187 | 3,495 |
| long | 15 | 4,782,969 | 4,782,969 | 5 | 81 | 32,768 |

The short traversal also covers $B=25{,}000$. At each depth discard the offsets bigger than 25,000 and require four remaining positions, including zero. Every violation for the smaller span occurs among starts for the larger one.

In the first program the shared multiplier is $1+3^K z$. In the second it is $4^{jP}$. A start must occur in the first period. The overlap allows the rest of the group to cross into the next one. The period of 4 modulo $3^d$ is $3^{d-1}$, so

$$
z=\frac{(4^{jP}\bmod 3^d)-1}{3^K}
$$

is a permutation of the labels at each depth. The checker applies it at 19 to compare all depth histories per root and at 57 to compare the **complete sets** of surviving labels. Aggregate counts alone would be a weaker test.

## 3. Reading the certificates

All files are ASCII with LF line endings. Read the large integers as text or arbitrary-precision integers. Spreadsheet floating-point conversions will lose digits.

- [Unit transcripts](certificates/units/) and [exponent transcripts](certificates/exponents/) contain the complete set of roots and all viable leaves at depth 57. A header gives $K,B,c,D,H$, followed in the unit file by the anchor count. A `root i` line contains the live counts at depths $D=19$ through $H=57$. Each `leaf i r` is the label $i+3^{D-K}r$ in that program's coordinates. The file ends with `end`.
- [coverage.tsv](certificates/coverage.tsv) records visited, live and discarded labels. The last column counts how many depth-57 labels a pruning step removes. Adding the final survivors gives $3^{45}$ for the short traversal and $3^{42}$ for the long traversal. These totals check partition arithmetic. Within each root the checker also requires at least as many live labels at depth $d$ as distinct leaf extensions $r$ modulo $3^{d-D}$. This necessary condition does not certify all pruned branches. A fabricated census could satisfy this identity. Rebuilding the traversals is what checks coverage.
- [starts.tsv](certificates/starts.tsv) contains the complete normalized first units and all of their passing offsets in powers of four from depth 57 onwards, restricted to starts meeting the target. Every line includes offset 0. The checker derives these lists directly from modular powers at 57, then tests both allowed extensions with arbitrary-precision Python arithmetic. A first unit can have two viable children, so the number of distinct units need not decrease at every depth.
- [counts.tsv](certificates/counts.tsv) has one row per span and tested depth. A dash means no list reached the target. The number of viable starts differs from the largest number of hits in a single window.
- [boundary.tsv](certificates/boundary.tsv) records all remaining configurations immediately below each claimed threshold. Its offsets are in powers of **four**. For a start $x$ at depth $d$, its carry column gives digit $d$ of the products $x4^t$. Adding $j3^d$ to $x$ adds $j$ to all those digits modulo 3. Each row contains a 0, a 1 and a 2, so no common extension works. Every list here has exactly the target size. This last fact is essential, since losing a position from a larger list might still leave enough positions.
- [witnesses.tsv](certificates/witnesses.tsv) uses ordinary exponents of **two** throughout. Add the offsets to the first exponent. Its next digits refer to those actual powers, which may realize a different lift from the canonical residue in the boundary table. The width-85 triple $0,2,8$ works for both short lengths. The width-101 quartet supplies the lower bound down to 63. All listed spans fit even when the interval lengths decrease by one.
- [SHA256SUMS](SHA256SUMS) binds the verification sources, tests and certificates. It detects changes relative to the saved manifest. An independent trust anchor is the Git revision of the complete repository.

## 4. Implementation details that affect the proof

**Unit traversal.** At $K$ the first $P$ positions contain exactly $2^{K-1}$ admissible units. The program enumerates all $P+B$ positions and checks the first-period count. The slope of every live row is 1 modulo 3. The image of every row appears in exactly two of the three lists before pruning. Removing an initial row whose earliest possible group already exceeds $B$ is permanent, since no digit extension creates a closer successor. The scratch array allows three full lists at each depth. Child buffers are disjoint from their parent and other children at that depth.

**Exponent traversal.** This program walks a full period at width 19 plus the overlap, assigns positions to every relevant block and retains the entire sorted list at a qualifying label. The expansion in Section 3 of the paper keeps both the middle carry and the quotient from the unreduced linear coefficient. At the transition from 38 to 57 the carry is reset to the full constant term of the high word. A position with current next digit $q\bmod3$ is sent to the two children other than $2-(q\bmod3)$.

**Word sizes.** Put $M=3^{19}=1{,}162{,}261{,}467$. In the multiplier search the high part of $a$ and its product with a root use unsigned 128-bit arithmetic after reduction modulo $3^{57-K}$. The sum is below $3^{57-K}3^{19-K}\le 3^{52}$. The digit recurrence has $q,w<3^{38}$, so $q+2w<3^{39}<2^{64}$. The maximum extension index is $3^{38}-1$. The exponent implementation stores digits below $M$ and has $3M<2^{32}$. Each product is widened before multiplication. The sum for the top word is below $3M^2<2^{64}$ after reducing the binomial coefficient. Modular multiplication for the period step uses doubling with reduction, and $4M^3<2^{128}$. The largest root history count is bounded by $3^{38}$, below $2^{64}$. No fixed-size integer stores the combined $3^{45}$ or $3^{42}$ totals.

**Adversarial checks.** The small cases enumerate every exponent in a full period plus the overlap. They check the sets of live labels, normalized starts, shorter spans and one more digit. One control needs the right endpoint. Others test a wrapped interval, no survivors, out-of-range inputs, simultaneous extensions and missing or corrupt certificate rows. The two large implementations use different parameterizations, but share the mathematical reduction. Cross-checking does not remove that common dependency.

## 5. Independent regeneration

The following POSIX commands generate a fresh set of all nine data files under a new temporary directory and compare them with the saved originals. All paths are relative to the repository root.

```sh
set -eu
out=$(mktemp -d)
mkdir "$out/units" "$out/exponents"
c++ -std=c++17 -O3 -pthread src/frontier.cpp -o "$out/frontier"
c++ -std=c++17 -O3 -pthread src/exponents.cpp -o "$out/periods"
"$out/frontier" 12 125000 4 19 57 4 > "$out/units/short.txt"
"$out/frontier" 15 4782969 5 19 57 4 > "$out/units/long.txt"
"$out/periods" 12 125000 4 19 4 > "$out/exponents/short.txt"
"$out/periods" 15 4782969 5 19 4 > "$out/exponents/long.txt"
python3 src/certificate.py "$out"
for f in units/short.txt units/long.txt exponents/short.txt exponents/long.txt \
         coverage.tsv starts.tsv counts.tsv witnesses.tsv boundary.tsv
do
    cmp "$out/$f" "certificates/$f"
done
```

The final Python step uses a supplied 101-digit residue as a lower-bound witness. Its search origin is unnecessary for verification. The checker converts it to an ordinary exponent by lifting the discrete logarithm one digit at a time, then checks every digit of each power independently.

## 6. Building the manuscript

The included vector figure is generated from the width-84 boundary row. Its optional regeneration needs ReportLab. PDF compilation uses pdfLaTeX with the New PX fonts, Source Sans Pro, Inconsolata and the packages listed in the preamble. A full TeX Live 2023 installation was used locally.

```sh
# Optional, only to redraw the included figure
python3 figures/last_lift.py
# Build twice to resolve links
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The paper and all certificates are included for offline use. Rebuilding with a different TeX installation may change PDF bytes.

## 7. Supplementary traversals

The [supplement](supplement/README.md) contains source and evidence for the count-only comparison with Ullberg and a backward check of the full long-window search. These checks use Rust and standard Python. They are separate from the main driver. The global SHA-256 file at the collection root covers the supplement.
