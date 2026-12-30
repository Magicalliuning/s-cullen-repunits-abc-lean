# Unconditional Finiteness of $s$-Cullen Repunits (`arXiv:2009.04052`)

A complete, unconditional, axiom-clean Lean 4 (`v4.36.0`) formalization of all results in:

> Jon Grantham and Hester Graves,
> *The abc Conjecture Implies That Only Finitely Many $s$-Cullen Numbers Are Repunits*,
> *Journal of Integer Sequences*, Vol. 24 (2021), Article 21.5.3 ([`arXiv:2009.04052`](https://arxiv.org/abs/2009.04052)).

## Exported Theorems

All statements are defined purely in terms of `Mathlib` in [`SCullenRepunits/Statement.lean`](SCullenRepunits/Statement.lean) with $C_{s,n} = n s^n + 1$ (`cullen s n`) and $R_{b,q} = \sum_{j=0}^{q-1} b^j = \frac{b^q - 1}{b - 1}$ (`repunit b q`), and proved unconditionally in [`SCullenRepunits.lean`](SCullenRepunits.lean):

1. **`SCullenRepunits.s_cullen_repunit_len3_finite`** (*Proposition 1*, unconditional): Only finitely many tuples $(s, n, b)$ with $s \ge 2$, $n \ge 3$, $b \ge 2$ satisfy $n s^n + 1 = b^2 + b + 1$.
2. **`SCullenRepunits.s_cullen_repunit_len_ge4_finite`** (*Proposition 2*, unconditional): Only finitely many tuples $(s, n, b, q)$ with $s \ge 2$, $n \ge 2$, $b \ge 2$, $q \ge 4$ satisfy $n s^n + 1 = \sum_{j=0}^{q-1} b^j$.
3. **`SCullenRepunits.s_cullen_repunit_tuples_finite`** (*Theorem 1*, tuple form, unconditional): Only finitely many tuples $(s, n, b, q)$ with $s, b \ge 2$ and $n, q \ge 3$ satisfy $n s^n + 1 = \sum_{j=0}^{q-1} b^j$.
4. **`SCullenRepunits.s_cullen_repunits_finite`** (*Theorem 1*, value-set form, unconditional): Only finitely many integers $m$ are simultaneously an $s$-Cullen number ($s \ge 2, n \ge 3$) and a repunit ($b \ge 2, q \ge 3$).
5. **`SCullenRepunits.s_cullen_repunit_fixed_s_finite`** (*Fixed-$s$ Corollary*, unconditional): For every fixed $s \ge 2$, only finitely many tuples $(n, b, q)$ with $n \ge 1$, $b \ge 2$, $q \ge 3$ satisfy $C_{s,n} = R_{b,q}$.
6. **`SCullenRepunits.s_cullen_infinite_family_n1`** & **`SCullenRepunits.s_cullen_infinite_family_n2_len3`** (*Section 3*): Explicit proofs that both excluded families ($n = 1$, and $n = 2, q = 3$ via Euler's square triangular numbers $2 s^2 = b(b+1)$) contain infinitely many $s \ge 2$.

## Proof Architecture

Builds unconditionally on [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, MIT license, Lean `v4.36.0`, independently verified at [`https://math.mit.edu/~drew/abc-lean/`](https://math.mit.edu/~drew/abc-lean/)) via `Theorems.abc_finite` at $\varepsilon = 1/6$. All logarithmic bounds from Grantham–Graves are carried out directly in pure natural-number exponent arithmetic (`s ^ (3 * n - 7) < n ^ 4` and `s ^ (11 * n - 21) < n ^ 10`).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Compiler flags**: `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`
- **Forbidden tokens**: Zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`
- **Axioms (`Audit.lean`)**: Strictly `[propext, Classical.choice, Quot.sound]` for all 7 exported theorems

Run `./replay.sh` to reproduce the full clean build and axiom audit.

## License

MIT License (see [`LICENSE`](LICENSE)).
