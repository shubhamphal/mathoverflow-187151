# MathOverflow 187151: Topological Pressure for Subshifts on a Countable Alphabet

Lean 4 and Mathlib formalization resolving [MathOverflow question 187151](https://mathoverflow.net/questions/187151)
(*"Topological pressure for subshifts on a countable alphabet"*, posed by Tom Kempton on
November 14, 2014) in the negative across all standard regularity classes, together with a sharp
positive coincidence theory, accompanied by a self-contained 25-page AMS paper
([`paper/mathoverflow_187151.pdf`](paper/mathoverflow_187151.pdf)).

## Mathematical Summary

Given a two-sided subshift `X` over a countable discrete alphabet `alpha`, a forbidden-word
presentation `F : Nat -> List alpha` defines decreasing countable-alphabet shifts of finite type
`upperShift F n` intersecting in `X`, while a transition-list presentation `(T, N)` with
symbol-dependent lookback memory `N : alpha -> Nat` defines increasing compact finite-alphabet
shifts of finite type `lowerShift T n` inside `X`. MathOverflow 187151 asks whether the lower
pressure limit `P^-(X, T, phi) = lim_n P_top(lowerShift T n, phi)` equals the upper Gurevich
pressure limit `P^+(X, F, phi) = lim_n P_G(upperShift F n, phi)` for regular potentials `phi`,
and when the resulting limit captures equilibrium thermodynamic behavior.

All proofs compile with zero `sorry` declarations and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`:

1. **General approximation hierarchy and lower-limit invariance (Theorems 2.1--2.4).** Every
   approximant is a subshift (`lowerShift T n` compact), the monotone limits satisfy the
   universal sandwich chain `P^- <= P_G <= P_top <= inf_n P_top(upperShift F n, phi)` and
   `P^- <= P^+`, `P^-` is invariant under the choice of transition presentation `(T, N)`, and the
   variational pressure `P_var(X, phi)` is bounded above by `P_top(X, phi)`.
2. **Spacing shift: entropy divergence and full finite gap cone (Theorems 3.1--3.10).** On the
   topologically mixing unbounded-memory hereditary spacing shift `renewalShift` over `Nat`,
   `P^-(X_ren, T, 0) = P_G(X_ren, 0) = log 2` (attained via `k`-nacci finite-memory truncations)
   whereas `P_G(upperShift F n, 0) = +infty` for all `n` in every forbidden presentation. The
   bounded two-cylinder Holder potentials `diagPotential c gamma B` give
   `P^- = P_G = c + log(1 + exp(-gamma))` and finite cylinder-independent
   `P^+ = max(B, c + log(1 + exp(-gamma)))`, realizing every pair `(alpha, beta)` in `R^2` with
   `alpha <= beta`.
3. **Upper variational principle and hereditary seven-way coincidence (Theorems 4.1--4.3).** For
   strongly one-symbol summable potentials with uniform vanishing variation,
   `P_var(X, phi) = P_top(X, phi) = inf_n P_top(upperShift F n, phi) < +infty` with existence of
   an equilibrium state whenever finite (proved via Misiurewicz empirical measures and Prokhorov
   tightness). Under hereditary finite-alphabet clamping and strong transition mixing, all seven
   thermodynamic quantities (`P^-`, `sup_n P_G(lowerShift T n, phi)`, `P_G`, `P_top`, `P^+`,
   `inf_n P_top(upperShift F n, phi)`, and `P_var`) coincide; on `renewalShift`, every
   local-Holder potential with `var_1(phi) < +infty` and finite upper Gurevich pressure at one
   stage is automatically strongly one-symbol summable and satisfies this coincidence.
4. **Non-hereditary 3-adic cascade shift: one-symbol strongly summable disproof (Theorems
   5.1--5.3 and 6.4).** On the topologically mixing 3-adic cascade shift `cascadeShift` with the
   one-symbol locally constant strongly exponentially summable potential `cascadePotential A`
   (`A > 0`), a Vitali interval-covering argument forces `P^- <= log(5/2)` (for `A >= 2`) and
   `P_G <= log(5/2)` across all transition presentations, while 3-adic ruler periodic orbits
   force `P^+, P_G^ret, P_top, P_var >= (2/3) * A - 5/6` across all forbidden presentations with
   finite upper Gurevich pressures and an equilibrium state, giving arbitrarily large finite gaps
   and resolving MathOverflow 187151 negatively at `A = 3` (`log(5/2) < 1 < 7/6`).
5. **One-symbol dichotomy, power-decay phase transition, and past dependence (Theorems
   6.1--6.3).** For one-symbol potentials on `renewalShift`, `P^- = P^+` holds if and only if
   `sum_a exp(psi(a)) < +infty`; the power-decay family `powerDecayPotential s` undergoes an
   exact phase transition at `s = 1`; and `conditionedFuturePressure` depends strictly on the
   conditioning left-infinite past.

## Key Definitions (`Mathoverflow187151.lean`)

| Declaration | Line | Role |
| --- | --- | --- |
| `Mathoverflow187151.shift` | [`Mathoverflow187151.lean#L11`](Mathoverflow187151.lean#L11) | Two-sided left shift (shift x)_j = x_{j+1} on Z -> alpha |
| `Mathoverflow187151.IsSubshift` | [`Mathoverflow187151.lean#L14`](Mathoverflow187151.lean#L14) | Closed two-sided shift-invariant subset X of Z -> alpha |
| `Mathoverflow187151.IsForbiddenPresentation` | [`Mathoverflow187151.lean#L34`](Mathoverflow187151.lean#L34) | Forbidden-word presentation F defining decreasing countable shifts of finite type upperShift F n intersecting in X |
| `Mathoverflow187151.upperShift` | [`Mathoverflow187151.lean#L38`](Mathoverflow187151.lean#L38) | n-th upper shift of finite type avoiding the first n forbidden words F(0), ..., F(n-1) |
| `Mathoverflow187151.IsTransitionPresentation` | [`Mathoverflow187151.lean#L47`](Mathoverflow187151.lean#L47) | Transition-list presentation (T, N) with symbol-dependent memory N : alpha -> Nat defining increasing compact finite-alphabet shifts of finite type lowerShift T n inside X |
| `Mathoverflow187151.lowerShift` | [`Mathoverflow187151.lean#L53`](Mathoverflow187151.lean#L53) | n-th lower shift of finite type built from the first n allowed transitions T(0), ..., T(n-1) |
| `Mathoverflow187151.IsHereditaryAt` | [`Mathoverflow187151.lean#L87`](Mathoverflow187151.lean#L87) | Hereditary finite-alphabet clamping property along A_0 subseteq A_1 subseteq ... exhausting alpha |
| `Mathoverflow187151.IsLocallyHolder` | [`Mathoverflow187151.lean#L96`](Mathoverflow187151.lean#L96) | Local Holder continuity of a potential phi : (Z -> alpha) -> R |
| `Mathoverflow187151.IsStronglyOneSummable` | [`Mathoverflow187151.lean#L120`](Mathoverflow187151.lean#L120) | Strong one-symbol exponential summability: phi(x) <= s(x_0) with sum_a exp(t * s(a)) < +infty for some t in (0, 1) |
| `Mathoverflow187151.topPressure` | [`Mathoverflow187151.lean#L148`](Mathoverflow187151.lean#L148) | Word topological pressure P_top(Y, phi) via exponential growth rate of finite-word partition sums in EReal |
| `Mathoverflow187151.gurevichPressure` | [`Mathoverflow187151.lean#L164`](Mathoverflow187151.lean#L164) | Gurevich loop pressure P_G(Y, phi) = sup_a P_G(Y, phi, a) over periodic points rooted at symbol a |
| `Mathoverflow187151.returnGurevichPressure` | [`Mathoverflow187151.lean#L176`](Mathoverflow187151.lean#L176) | First-return Gurevich pressure over periodic orbits making a single visit to the root symbol |
| `Mathoverflow187151.conditionedFuturePressure` | [`Mathoverflow187151.lean#L188`](Mathoverflow187151.lean#L188) | Past-conditioned future pressure along a fixed left-infinite past in X |
| `Mathoverflow187151.variationalPressure` | [`Mathoverflow187151.lean#L209`](Mathoverflow187151.lean#L209) | Variational pressure sup_mu (h_mu(sigma) + integral phi d mu) over shift-invariant Borel probability measures supported on X with integrable potential |
| `Mathoverflow187151.IsEquilibriumState` | [`Mathoverflow187151.lean#L216`](Mathoverflow187151.lean#L216) | Shift-invariant probability measure supported on X attaining finite variational pressure |
| `Mathoverflow187151.renewalShift` | [`Mathoverflow187151.lean#L223`](Mathoverflow187151.lean#L223) | Topologically mixing unbounded-memory spacing subshift X_ren subseteq Nat^Z |
| `Mathoverflow187151.diagPotential` | [`Mathoverflow187151.lean#L250`](Mathoverflow187151.lean#L250) | Three-parameter bounded two-cylinder diagonal potential phi_{c, gamma, B} on Nat^Z realizing the full finite gap cone |
| `Mathoverflow187151.powerDecayPotential` | [`Mathoverflow187151.lean#L256`](Mathoverflow187151.lean#L256) | One-symbol power-decay potential Phi_s on Nat^Z exhibiting the s = 1 phase transition on X_ren |
| `Mathoverflow187151.cascadeShift` | [`Mathoverflow187151.lean#L274`](Mathoverflow187151.lean#L274) | Topologically mixing non-hereditary 3-adic multiscale subshift X_cas over CascadeSym |
| `Mathoverflow187151.cascadePotential` | [`Mathoverflow187151.lean#L331`](Mathoverflow187151.lean#L331) | One-symbol locally constant strongly exponentially summable potential phi_A on X_cas separating P^- and P^+ |

## Exported Theorems (`Mathoverflow187151.lean`)

| Declaration | Line | Paper | Summary |
| --- | --- | --- | --- |
| `Mathoverflow187151.subshift_of_presentations` | [`Mathoverflow187151.lean#L914`](Mathoverflow187151.lean#L914) | Theorem 2.1 | Subshift property of all approximants, compactness of lowerShift T n, subshift closure of X, and monotone inclusions |
| `Mathoverflow187151.pressure_approximation_inequalities` | [`Mathoverflow187151.lean#L1061`](Mathoverflow187151.lean#L1061) | Theorem 2.2 | Universal monotonicity, convergence, and sandwich inequalities linking P^-, P_G, P_G^ret, P_top, P^+, and inf_n P_top(upperShift F n, phi) |
| `Mathoverflow187151.lower_limit_presentation_invariance` | [`Mathoverflow187151.lean#L1117`](Mathoverflow187151.lean#L1117) | Theorem 2.3 | Intrinsic invariance of the lower pressure limit P^-(X, T, phi) across all transition presentations (T, N) of X |
| `Mathoverflow187151.variational_le_topPressure` | [`Mathoverflow187151.lean#L1321`](Mathoverflow187151.lean#L1321) | Theorem 2.4 | General half-variational upper bound P_var(X, phi) <= P_top(X, phi) <= inf_n P_top(upperShift F n, phi) |
| `Mathoverflow187151.renewalShift_presentations_and_mixing` | [`Mathoverflow187151.lean#L1584`](Mathoverflow187151.lean#L1584) | Theorem 3.1 | Forbidden presentation, symbol-dependent transition presentation, strong transition mixing, topological mixing, and hereditary clamping of X_ren |
| `Mathoverflow187151.renewalShift_not_bounded_memory` | [`Mathoverflow187151.lean#L1720`](Mathoverflow187151.lean#L1720) | Theorem 3.2 | Nonexistence of any uniformly bounded-memory transition presentation of X_ren |
| `Mathoverflow187151.renewalShift_loop_count` | [`Mathoverflow187151.lean#L2171`](Mathoverflow187151.lean#L2171) | Theorem 3.3 | Exact 2^{L-1} count of 0-rooted L-periodic orbits in X_ren, P_G(X_ren, 0) = log 2, and P_top(X_ren, 0) = +infty |
| `Mathoverflow187151.renewalShift_knacci_lower_entropy` | [`Mathoverflow187151.lean#L2500`](Mathoverflow187151.lean#L2500) | Theorem 3.4 | Unique k-nacci growth rate lambda_M in (1, 2) of renewalTrunc M with P_G = P_top = log lambda_M converging up to log 2 |
| `Mathoverflow187151.renewalShift_entropy_disproof` | [`Mathoverflow187151.lean#L2749`](Mathoverflow187151.lean#L2749) | Theorem 3.5 | Topological entropy separation on X_ren: P^- = P_G = log 2 versus P_G(upperShift F n, 0) = +infty for all n in every forbidden presentation |
| `Mathoverflow187151.diagPotential_regularity_and_fullShift_bound` | [`Mathoverflow187151.lean#L3179`](Mathoverflow187151.lean#L3179) | Theorem 3.6 | Two-cylinder Holder continuity, uniform upper bound, and exact full-shift pressure of diagPotential c gamma B |
| `Mathoverflow187151.renewalShift_diagPotential_partition` | [`Mathoverflow187151.lean#L3340`](Mathoverflow187151.lean#L3340) | Theorem 3.7 | Exact 0-rooted L-loop partition sum exp(L * c) * (1 + exp(-gamma))^{L-1} of diagPotential c gamma B on X_ren |
| `Mathoverflow187151.renewalShift_diagPotential_lower_limit` | [`Mathoverflow187151.lean#L3366`](Mathoverflow187151.lean#L3366) | Theorem 3.8 | Exact lower limit P^- = P_G = c + log(1 + exp(-gamma)) across all transition presentations of X_ren |
| `Mathoverflow187151.renewalShift_diagPotential_upper_limit` | [`Mathoverflow187151.lean#L3573`](Mathoverflow187151.lean#L3573) | Theorem 3.9 | Exact finite cylinder-independent upper limit P^+ = max(B, c + log(1 + exp(-gamma))) with strict finite gap for B > c + log(1 + exp(-gamma)) |
| `Mathoverflow187151.renewalShift_realizes_full_finite_gap_cone` | [`Mathoverflow187151.lean#L3721`](Mathoverflow187151.lean#L3721) | Theorem 3.10 | Realization of the entire finite gap cone {(alpha, beta) in R^2 : alpha <= beta} as (P^-, P^+) on X_ren |
| `Mathoverflow187151.upper_variational_principle` | [`Mathoverflow187151.lean#L5182`](Mathoverflow187151.lean#L5182) | Theorem 4.1 | Non-compact Misiurewicz-Prokhorov upper variational principle and equilibrium-state existence under strong one-symbol summability |
| `Mathoverflow187151.hereditary_seven_way_coincidence` | [`Mathoverflow187151.lean#L6164`](Mathoverflow187151.lean#L6164) | Theorem 4.2 | Seven-way thermodynamic coincidence and equilibrium-state existence on hereditary strongly transition-mixing subshifts |
| `Mathoverflow187151.renewalShift_var1_finite_coincidence` | [`Mathoverflow187151.lean#L6714`](Mathoverflow187151.lean#L6714) | Theorem 4.3 | Automatic one-symbol summability and seven-way coincidence on X_ren under var_1(phi) < +infty and one finite upper Gurevich stage |
| `Mathoverflow187151.cascadeShift_presentations_and_mixing` | [`Mathoverflow187151.lean#L7085`](Mathoverflow187151.lean#L7085) | Theorem 5.1 | Forbidden presentation, symbol-dependent transition presentation, and topological mixing of the 3-adic cascade subshift X_cas |
| `Mathoverflow187151.cascadeShift_oneSymbol_summable_disproof` | [`Mathoverflow187151.lean#L7664`](Mathoverflow187151.lean#L7664) | Theorem 5.2 | One-symbol locally constant strongly exponentially summable separation on X_cas: P^-, P_G <= log(5/2) versus P^+, P_G^ret, P_top, P_var >= (2/3)*A - 5/6 |
| `Mathoverflow187151.cascadeShift_arbitrarily_large_summable_gap` | [`Mathoverflow187151.lean#L8219`](Mathoverflow187151.lean#L8219) | Theorem 5.3 | Arbitrarily large strict finite gap P^- <= log(5/2) < log(5/2) + max(0, G) + 1 <= P^+ across all presentations of X_cas |
| `Mathoverflow187151.renewalShift_oneSymbol_coincidence_iff` | [`Mathoverflow187151.lean#L8779`](Mathoverflow187151.lean#L8779) | Theorem 6.1 | Exact summability dichotomy P^- = P^+ iff sum_a exp(psi(a)) < +infty for one-symbol potentials on X_ren |
| `Mathoverflow187151.renewalShift_powerDecay_phase_transition` | [`Mathoverflow187151.lean#L8818`](Mathoverflow187151.lean#L8818) | Theorem 6.2 | Exact phase transition at s = 1 for the power-decay one-symbol potential Phi_s on X_ren |
| `Mathoverflow187151.renewalShift_conditioned_future_past_dependence` | [`Mathoverflow187151.lean#L8968`](Mathoverflow187151.lean#L8968) | Theorem 6.3 | Strict dependence of conditionedFuturePressure on bounded versus unbounded staircase left-infinite pasts in X_ren |
| `Mathoverflow187151.mathoverflow_187151` | [`Mathoverflow187151.lean#L9089`](Mathoverflow187151.lean#L9089) | Theorem 6.4 | Standalone negative resolution of MathOverflow 187151 via (X_cas, phi_3) with finite strictly unequal lower and upper pressure limits |

## Repository Layout

- `Mathoverflow187151.lean` -- standalone Lean 4 entry point (59 public definitions and inductive
  types, and 24 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 24 exported theorems.
- `paper/mathoverflow_187151.tex`, `paper/mathoverflow_187151.pdf` -- self-contained 25-page AMS
  paper aligned 1-to-1 with `Mathoverflow187151.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
