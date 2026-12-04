# oeis-a372536

Lean 4 formalization and companion paper resolving both arithmetic conjectures of
Paul D. Hanna (May 10, 2024) on OEIS sequence A372536
(`https://oeis.org/A372536`), the integer sequence `a(n)` (`n >= 1`,
`1, 6, 39, 270, 1959, 14724, ...`) whose ordinary generating function
`A(X) = sum_{n >= 1} a(n) X^n` satisfies `A(A(X)^2 / (1 + 3 A(X))^2) = X A(X)`:
`3 | a(n)` for every `n >= 2` (with exact biconditional `3 | a(n) <-> 2 <= n` for
`n >= 1`, accounting for the initial term `a(1) = 1`) and `a(4^n + 1) mod 9 = 6`,
`a(2 * 4^n + 1) mod 9 = 3` for every `n >= 0`.

Embedding `A(X)` and its compositional inverse `R(X) = sum_{n >= 1} r(n) X^n` into
the universal one-parameter family `A_r(A_r(X)^2 / (1 + r A_r(X))^2) = X A_r(X)`
over every commutative ring `R`, with polynomial coefficients `P_n(c), Q_n(c)` in
`Z[c]`, the formalization establishes unique characteristic-free existence,
functoriality, and all five of Hanna's reversion identities; a nonlinear
continued-fraction kernel equation yielding `a_2(n) = 4^(n - 1)`, sign change at
`c = 1`, strict positivity and bounds `(2 c)^(n - 1) <= a_c(n) <= C_n c^(n - 1)`
for all `c >= 4`, and exact Catalan leading and subleading coefficients of `P_n`
and `Q_n`; binary Hamming-weight divisibility `c^popcount(n - 1) | P_n(c), Q_n(c)`
(giving `3^popcount(n - 1) | a(n), r(n)`); linear and quadratic `2`-Mahler
equations giving closed forms for `[c^1]` and `[c^2]` of `P_n` and `Q_n` and sharp
all-index classifications of `a(n)` and `r(n)` modulo `9` and modulo `27`; and an
explicit `21`-state `2`-automaton computing `a(m + 1) mod 27`.

## Layout

- `OeisA372536.lean` -- self-contained formalization in namespace `OeisA372536`
  (importing only `Mathlib.RingTheory.PowerSeries.Substitution`), with 20 public
  definitions and 41 exported theorems.
- `Challenge.lean` and `Solution.lean` -- statement and solution modules paired via
  `comparator.json`.
- `paper/oeis_a372536.tex` and `paper/oeis_a372536.pdf` -- companion paper.
- `formalization.yaml` -- project and alignment metadata.

## Verification

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

## License

Apache-2.0 (see `LICENSE`).
