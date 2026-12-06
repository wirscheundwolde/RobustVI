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
| Algorithm 1 (all runs) | `IsRunOfApplyA` (`SweepRun`, `FoldRun`); one run: `applyA` | `Algorithm.lean` |
| Lemmas 4.3, 4.4 | `sweepRun_eq`, `round_spec` | `Algorithm.lean` |
| **Theorem 4.2** | `applyA_run_eq` (every run), `applyA_eq` | `Algorithm.lean` |
| Lemma D.1 | `Aop_nonexpansive` | `ERVI.lean` |
| Lemmas D.2, D.3 | `Uinf_fixed`, `Uinf_eq_V` | `ERVI.lean` |
| Algorithm 2 (ERVI) | `ervi`; termination: `ervi_terminates` | `ERVI.lean` |
| **Theorem 5.1** | `ervi_correct` | `ERVI.lean` |
| Lemma 4.5 (`L_p` oracle) | `lp_escape` | `Oracles.lean` |
| Lemma E.1 (`χ²` oracle) | `chi2_escape` | `Oracles.lean` |
| Lemma E.2 (KL oracle) | `kl_escape` | `Oracles.lean` |
| Def. 2.3 (value via policies) | `policyValue`, `policyValue_eq_V` | `Policy.lean` |
| Theorem A.1 (nature) | `natureOpt`, `nature_optimal` | `Policy.lean` |

## Modelling choices

- **Value vectors** are `S → ℝ`. Where the paper works over `ℝ≥0^S`, the theorems take
  `0 ≤ x` as a hypothesis.
- **The value `V`** is defined as `sup_n ℬⁿ(0)`. `Policy.lean` shows that this equals the value
  of Def. 2.3 (`policyValue_eq_V`). Nature plays memoryless policies `π_N(s, α) ∈ 𝒫(s, α)`. The
  player plays deterministic Markov policies, meaning the action may depend on the time step.
  The expected total reward is the supremum of the n-step expected rewards, which are defined
  by the usual backward recursion. Doing it this way avoids constructing path measures. For
  memoryless player policies we prove only `memorylessValue_le_V`. The reverse inequality is the
  sufficiency of memoryless policies, which the paper cites from Meggendorfer et al. (2025) rather
  than proving. `nature_optimal` is nature's half of Theorem A.1: the memoryless policy that is
  greedy for `V` is optimal. The paper's assumption that `V` is finite appears as the hypothesis
  `FiniteValue`: the iterates are bounded.
- **Algorithm 1**: `SweepRun` / `FoldRun` describe every run, including every order in which
  line 7 promotes escaping states. Theorem 4.2 (`applyA_run_eq`) holds for all runs. `applyA` is
  one concrete run.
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
