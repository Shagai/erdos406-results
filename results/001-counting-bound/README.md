# A uniform counting bound for Erdős Problem #406

Lean formalization by Jorge Camarero Vera.

For a nonzero 3-adic integer `u` and natural numbers `a` and `X` with `X ≥ 2`,
let `N_u(a, X)` count the exponents `a ≤ n < a + X` for which every ternary
digit of `u · 2^n` is 0 or 1. Lean proves

```text
N_u(a, X) ≤ 200 · X^β
0.57716455 < β < 0.57716456
N_u(a, X) ≤ 200 · X^0.577165
```

The inequalities use real powers of the natural number `X`. The last line
rounds the exponent upward to the exact rational `577165 / 1000000`. The
same constant also works with the tighter rational exponent
`57716456 / 100000000`.

For ordinary integer powers, `u = 1` and `a = 0`. The count `N(X)` includes
`n = 0` and counts integers `2^n` whose base-3 expansion omits the digit 2.
The formalization checks this identification by proving that the 3-adic
digit of any natural number `m` in position `i` equals
`(m / 3^i) % 3` using natural-number division. Thus the exact and rounded
bounds both apply to `N(X)` for every integer `X ≥ 2`.

The positive-power upper bound is compatible with infinitely many
exceptions. The finiteness question remains open.
[Erdős Problem #406](https://www.erdosproblems.com/406)

This package contains the uniform counting bound. The earlier repository
formalizes other results on the same problem.
[erdos406-lean](https://github.com/Shagai/erdos406-lean)

## Lean statements

The declarations below are in the namespace `Erdos406.Counting`. Import
`Counting` to use them.

| Declaration | Statement |
| --- | --- |
| `cleanCount` | Count in the half-open interval of natural exponents, using the 3-adic digit predicate `Clean`. |
| `cleanCount_le_exact` | Uniform bound `200 · X^β` for `u ≠ 0` and `X ≥ 2`. |
| `beta_bounds` | Strict rational enclosure of the exact exponent `beta`. |
| `cleanCount_le_rational` | Uniform bound with exponent `57716456 / 100000000`. |
| `cleanCount_le_rounded` | Uniform bound with exponent `577165 / 1000000`. |
| `ordinaryCount_eq` | Equality of the natural-number digit count and `cleanCount 1 0 X`. |
| `ordinaryCount_le_exact`, `ordinaryCount_le_rounded` | Exact and rounded bounds on the ordinary integer count. |

The exact bound, exponent enclosure, and corollaries are in
[`Counting/Final.lean`](Counting/Final.lean),
[`Counting/Exponent.lean`](Counting/Exponent.lean), and
[`Counting/Corollaries.lean`](Counting/Corollaries.lean), respectively.

## Reproduce the checks

Use Linux with Git, Python 3 and Elan available on your path. Run these
commands from a checkout of this repository. [Elan](https://github.com/leanprover/elan)

```sh
lake exe cache get
lake build
python3 audit_axioms.py
```

Elan selects Lean `v4.12.0` from `lean-toolchain`. The Lake files pin Mathlib
to `809c3fb3b5c8f5d7dace56e200b426187516535a` and lock all transitive
dependencies. The cache command downloads compiled public dependencies.
Lake builds this package's source in the checkout.

The audit checks the release signatures and runs `#print axioms` on the
main theorems, the integer bridge, and supporting declarations. The script
fails on missing reports or any axiom outside `propext`, `Classical.choice`,
and `Quot.sound`. GitHub Actions runs the build and the same audit on Linux.
[`Audit.lean`](Audit.lean)
