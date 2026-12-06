# RobustVI

Lean 4 / Mathlib formalization of *Solving Undiscounted Robust MDPs with General Uncertainty Sets*.

All files compile with no `sorry`. The main theorems depend only on the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Map from paper to Lean

| Paper | Lean | File |
|---|---|---|
| Def. 2.1 robust MDP (compact uncertainty sets) | `RMDP` | `Basic.lean` |
| Def. 2.4 robust Bellman operator `ℬ` | `RMDP.B` | `Basic.lean` |
| Defs. 3.1, 3.2 escapes, traps, `𝒯_x^λ` | `Escapes`, `IsTrap`, `trapSet` | `Basic.lean` |
| Def. 3.5 sound operator `𝒜` | `Aop` | `Basic.lean` |
| Lemma 3.3 | `trapSet_isTrap`, `subset_trapSet` | `Basic.lean` |
| Lemma 3.6 | `Aop_eq_max` | `Basic.lean` |
| Lemma 3.9 | `isTrap_iff` | `Basic.lean` |
| Lemma 3.10 | `trapSet_mono` | `Basic.lean` |
| Lemma 3.11 | `mem_trapSet_iff`, `trapSet_eq`, `trapSet_anti_x` | `Basic.lean` |
| Lemma 3.12 | `Aop_mono` | `Basic.lean` |
| Lemma B.1 (1)–(3) | `Aop_le_B`, `Aop_eq_B`, `Aop_iterate_eq` | `Basic.lean` |
| Lemma 3.13 | `Aop_V`, `V_le_of_fixed` | `Basic.lean` |
| Theorem 3.14 | `le_V_of_le_Aop` | `Basic.lean` |
| **Theorem 3.8 (soundness)** | `soundness` | `Basic.lean` |
| Theorem C.1 | `exists_supp_subset_iff` | `Algorithm.lean` |
| Theorem 4.1 | `escapes_iff` | `Algorithm.lean` |
| Algorithm 1 | `applyA` (`sweep`, `round`) | `Algorithm.lean` |
| Lemmas 4.3, 4.4 | `sweep_eq`, `round_spec` | `Algorithm.lean` |
| **Theorem 4.2** | `applyA_eq` | `Algorithm.lean` |
| Lemma D.1 | `Aop_nonexpansive` | `ERVI.lean` |
| Lemmas D.2, D.3 | `Uinf_fixed`, `Uinf_eq_V` | `ERVI.lean` |
| Algorithm 2 (ERVI) | `ervi` | `ERVI.lean` |
| **Theorem 5.1** | `ervi_correct` | `ERVI.lean` |
| Lemma 4.5 (`L_p` oracle) | `lp_escape` | `Oracles.lean` |
| Lemma E.1 (`χ²` oracle) | `chi2_escape` | `Oracles.lean` |
| Lemma E.2 (KL oracle) | `kl_escape` | `Oracles.lean` |

## Modelling choices

- **Value vectors** are `S → ℝ`. Where the paper works over `ℝ≥0^S`, the theorems take
  `0 ≤ x` as a hypothesis.
- **The value `V`** is defined as `sup_n ℬⁿ(0)`. The proof of Lemma 3.13 calls this
  characterization "well known". The policy-based Definition 2.3 and Theorem A.1 (optimal
  policies are attained) are **not** formalized: they would need path measures. The paper's
  assumption that `V` is finite appears as the hypothesis `FiniteValue`: the iterates are bounded.
- **Algorithm 1**: the nondeterministic choice in line 7 (which escaping state is promoted) is
  resolved by `Classical.choose`. The correctness proof (`sweep_eq`) uses only the fact that the chosen state escapes.
- **Algorithm 2** is modelled by its sequence of iterates. `ervi ε` returns the first return
  point in execution order, or `none` if there is none. Theorem 5.1 proves that ERVI returns
  `some (L, U)` and that `U s - L s ≤ ε` holds at **every** state, which includes `s_I`.
- **Oracle lemmas**: the uncertainty set is `{δ ∈ Δ(S) | supp δ ⊆ S₀, d(δ, μ) ≤ ρ}`. Lemma 4.5
  assumes `supp μ ⊆ S₀`. Lemmas E.1 and E.2 assume `supp μ = S₀`. The paper gives only proof
  sketches for E.1 and E.2; here both are fully proved.
- Not formalized: the examples, the complexity remark in Sec. 4.2, the Julia implementation,
  and the experiments.

## Building

```
lake exe cache get
lake build
```
