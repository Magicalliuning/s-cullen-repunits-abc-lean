import Mathlib

/-!
# Target statements: Finiteness of $s$-Cullen repunits (`arXiv:2009.04052`)

Pure-Mathlib statement definitions for all results of:
Jon Grantham and Hester Graves,
*The abc Conjecture Implies That Only Finitely Many $s$-Cullen Numbers Are Repunits*,
*Journal of Integer Sequences*, Vol. 24 (2021), Article 21.5.3 (`arXiv:2009.04052`).
-/

namespace SCullenRepunits

/-- The `s`-Cullen number `C_{s, n} = n * s ^ n + 1`. -/
def cullen (s n : ℕ) : ℕ :=
  n * s ^ n + 1

/-- The base-`b` length-`q` repunit `∑ j ∈ Finset.range q, b ^ j = (b ^ q - 1) / (b - 1)`. -/
def repunit (b q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range q, b ^ j

/-- **Proposition 1 (`arXiv:2009.04052`)**: Only finitely many tuples `(s, n, b)` with
`s ≥ 2`, `n ≥ 3`, `b ≥ 2` satisfy `n * s ^ n + 1 = b ^ 2 + b + 1`. -/
abbrev LengthThreeTuplesFiniteStatement : Prop :=
  {p : ℕ × ℕ × ℕ | 2 ≤ p.1 ∧ 3 ≤ p.2.1 ∧ 2 ≤ p.2.2 ∧
    cullen p.1 p.2.1 = repunit p.2.2 3}.Finite

/-- **Proposition 2 (`arXiv:2009.04052`)**: Only finitely many tuples `(s, n, b, q)` with
`s ≥ 2`, `n ≥ 2`, `b ≥ 2`, `q ≥ 4` satisfy `n * s ^ n + 1 = (b ^ q - 1) / (b - 1)`. -/
abbrev LengthGeFourTuplesFiniteStatement : Prop :=
  {p : ℕ × ℕ × ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 2 ≤ p.2.2.1 ∧ 4 ≤ p.2.2.2 ∧
    cullen p.1 p.2.1 = repunit p.2.2.1 p.2.2.2}.Finite

/-- **Main Theorem (tuple form, `arXiv:2009.04052` Theorem 1)**: Only finitely many tuples
`(s, n, b, q)` with `s, b ≥ 2` and `n, q ≥ 3` satisfy `n * s ^ n + 1 = (b ^ q - 1) / (b - 1)`. -/
abbrev MainTuplesFiniteStatement : Prop :=
  {p : ℕ × ℕ × ℕ × ℕ | 2 ≤ p.1 ∧ 3 ≤ p.2.1 ∧ 2 ≤ p.2.2.1 ∧ 3 ≤ p.2.2.2 ∧
    cullen p.1 p.2.1 = repunit p.2.2.1 p.2.2.2}.Finite

/-- **Main Theorem (value-set form, `arXiv:2009.04052` Theorem 1)**: Only finitely many integers
`m` are simultaneously an `s`-Cullen number `C_{s, n}` (`s ≥ 2, n ≥ 3`) and a repunit
`repunit b q` (`b ≥ 2, q ≥ 3`). -/
abbrev MainValuesFiniteStatement : Prop :=
  {m : ℕ | ∃ s n b q : ℕ, 2 ≤ s ∧ 3 ≤ n ∧ 2 ≤ b ∧ 3 ≤ q ∧
    m = cullen s n ∧ m = repunit b q}.Finite

/-- **Fixed-`s` Corollary (`arXiv:2009.04052` Section 1)**: For every fixed `s ≥ 2`, only finitely
many tuples `(n, b, q)` with `n ≥ 1`, `b ≥ 2`, `q ≥ 3` satisfy `C_{s, n} = repunit b q`. -/
abbrev FixedSCorollaryStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    {p : ℕ × ℕ × ℕ | 1 ≤ p.1 ∧ 2 ≤ p.2.1 ∧ 3 ≤ p.2.2 ∧
      cullen s p.1 = repunit p.2.1 p.2.2}.Finite

/-- **Known Infinite Family 1 (`n = 1`, `arXiv:2009.04052` Section 3)**: Infinitely many `s ≥ 2`
satisfy `C_{s, 1} = repunit b q` for some `b ≥ 2, q ≥ 3`. -/
abbrev InfiniteFamilyN1Statement : Prop :=
  {s : ℕ | 2 ≤ s ∧ ∃ b q : ℕ, 2 ≤ b ∧ 3 ≤ q ∧ cullen s 1 = repunit b q}.Infinite

/-- **Known Infinite Family 2 (`n = 2, q = 3`, Euler square triangular numbers,
`arXiv:2009.04052` Section 3)**: Infinitely many `s ≥ 2` satisfy `C_{s, 2} = repunit b 3`
for some `b ≥ 2`. -/
abbrev InfiniteFamilyN2Len3Statement : Prop :=
  {s : ℕ | 2 ≤ s ∧ ∃ b : ℕ, 2 ≤ b ∧ cullen s 2 = repunit b 3}.Infinite

end SCullenRepunits
