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
- **Uncertainty sets**: all results up to Theorem 5.1 hold for arbitrary nonempty compact sets
  `𝒫(s, α) ⊆ Δ(S)`. Only the oracle lemmas in `Oracles.lean` fix a shape: there the set is a
  distance ball `{δ ∈ Δ(S) | supp δ ⊆ S₀, d(δ, μ) ≤ ρ}`, because Lemmas 4.5, E.1 and E.2 are
  about such balls. Lemma 4.5 assumes `supp μ ⊆ S₀`. Lemmas E.1 and E.2 assume `supp μ = S₀`.
  The paper gives only proof sketches for E.1 and E.2; here both are fully proved.
- Not formalized: the complexity remark in Sec. 4.2, the Julia implementation, and the
  experiments.

## Verified implementation

ERVI runs over exact rationals, for any oracle that computes `q_x(s, α)`, and is instantiated for
interval, `L∞` and `L₁` uncertainty sets. The code is in four layers:

| Layer | Contents | Files |
|---|---|---|
| Specification | Algorithms 1 and 2 over `Fin n → ℚ` with `Finset`s; proved equal to `𝒜` and sound/terminating | `Exec/Generic.lean` |
| Oracles | Box filling (threshold argument, no sorting); interval, `L∞`, `L₁` oracles proved exact | `Exec/BoxFill.lean`, `Exec/Instances.lean` |
| Implementation | Plain `Vector Rat n` code, core Lean only, compiled natively | `Impl/Core.lean` |
| Refinement | Each implementation function equals its specification | `Impl/Refine.lean` |

Main theorems (`Impl/Refine.lean`), for an oracle `O` whose specification is correct for `M`:

- `Oracle.ervi_sound`: if `O.ervi ε fuel = some (L, U)` then `L ≤ V ≤ U` and `U - L ≤ ε`
  everywhere.
- `Oracle.ervi_terminates`: if `V` is finite, some fuel makes `O.ervi ε fuel` return.
- `IntervalData.ervi_sound`/`ervi_terminates`, and the same for `LinfData` and `L1Data`: the
  same for the concrete oracles, with no assumption on the oracle. For `L∞`, `LinfData.toExec.toRMDP`
  has exactly the `L∞` balls as uncertainty sets (`Exec.LinfData.linf_P`).

The `L₁` oracle moves mass `min(ρ/2, 1)` from the highest-value states (by box filling) to a
lowest-value state. The `L∞` oracle is the interval oracle with bounds `max 0 (μ - ρ)` and
`min 1 (μ + ρ)`.

`Impl/Main.lean` runs the example of Fig. 1 with each kind of set, and chains of up to 20 states
whose zero-reward self-loops create end components:

```
lake build ervi && .lake/build/bin/ervi
```

### Storm models

`ervi FILE.drn (reach|reward) LABEL [1/ε]` reads an interval MDP in Storm's DRN format
(`Impl/Drn.lean`) and computes the robust `Pmax=? [F LABEL]` (`reach`) or `Rmax=? [F LABEL]`
(`reward`, state rewards only); the player maximizes and nature minimizes. Models are stored
sparsely (`SparseData`: successor lists with bounds), and the oracle works on the support only;
`SparseData.correct` proves it exact. The data is checked with `SparseData.valid`, after which
`SparseData.ervi_sound_of_valid` applies. The parser and the
objective encodings are not verified.

On Storm's test models (`resources/examples/testfiles/imdp`), the bounds at the initial state
contain the robust values expected by Storm's `RobustMdpPrctlModelCheckerTest`:

| Model | Objective | Storm | ERVI bounds | ε |
|---|---|---|---|---|
| tiny-01, tiny-03 | `Pmax F target` | 0.4 | [0.4, 0.4001] | 10⁻⁴ |
| tiny-04 | `Pmax F target` | 1 | [0.99993, 1.00001] | 10⁻⁴ |
| tiny-05 | `Pmax F target` | 0.3 | [0.3, 0.3001] | 10⁻⁴ |
| tiny-09, tiny-11 | `Rmax F target` | 1.25 | [1.24992, 1.25002] | 10⁻⁴ |
| tiny-14 | `Rmax F target` | 2.25 | [2.24992, 2.25002] | 10⁻⁴ |
| crowds-quotient-3-5 | `Pmax F observe0Greater1` | 0.1383409 | [0.13066, 0.14066] | 10⁻² |
| crowds-quotient-3-5 | `Pmax F observe0Greater1` | 0.1383409 | [0.13751, 0.13851] | 10⁻³ |
| brp-16-2 (614 states) | `Pmax F target` | (not tested in Storm) | [0.000001, 0.000101] | 10⁻⁴ |

`Impl/Core.lean` imports no Mathlib, so the executable builds in seconds. `fuel` only bounds the
number of iterations; `none` means it ran out. Arithmetic is exact.

The sparse solver includes the optimizations from App. F of the paper, all verified:

* **Worklist `𝒜`** (`Oracle.soundFast`). Positive thresholds are processed in decreasing order
  (`groups`), and each sweep only re-checks pairs whose support contains a newly removed state
  (`sweepFast`, driven by `SparseData.aff`). `Oracle.toR_soundFast` proves that the result equals
  `𝒜` under a locality assumption (`Oracle.Local`), which `SparseData.aff_local` establishes.
  Nonpositive thresholds are skipped; the proof appends them as empty sweeps.
* **Stall exit** in the for loop of Algorithm 2 (`forLoop`): if `min(U, 𝒜U) = U` without
  `𝒜U ≤ U`, the remaining iterations cannot change `U`, so the round gives up early
  (`forQ_stuck`).
* `SparseData.ervi` uses both; `ervi_sound_of_valid`/`ervi_terminates_of_valid` are about it.

The escape test still uses Theorem 4.1 (an oracle call on the indicator vector); with sparse
supports this is cheap. Times: tiny models ≤ 5 ms, crowds 0.5 s at ε = 10⁻² and 22 s at 10⁻³
(before: 57 s), brp-16-2 0.6 s at 10⁻² and 0.4 s at 10⁻⁴ (before: 5 s and 400 s). On crowds the
remaining cost is the for loop of Algorithm 2 in rounds whose lower bound is not yet within ε of
`V`: `U` keeps decreasing there, so the loop runs all `⌈1/ε'⌉` iterations.

### Deciding whether the value is finite

ERVI assumes a finite value (`FiniteValue`: the Bellman iterates from `0` are bounded) and
otherwise does not terminate. `Oracle.finCheck` decides this before ERVI runs. It works for any
uncertainty set, using only oracle calls on 0/1 vectors. The executable runs it first and skips
ERVI when the value is infinite.

* **Theory** (`Finite.lean`). There are two certificates:
  * `FinCert stage`: every state-action pair either has a zero-reward distribution that stays
    at stages ≤ its own, or one that reaches a lower stage. `finiteValue_of_finCert` builds an
    explicit `x ≥ 0` with `ℬ x ≤ x`.
  * `InfCert G lev`: on a nonempty `G` the player has actions whose distributions all stay in
    `G` and, level by level, reach positive reward. `not_finiteValue_of_infCert` shows that
    the iterates grow without bound.
* **Algorithm** (`Impl/FinCore.lean`), a Büchi-style nested fixpoint:
  * An action is safe for a candidate set `C` iff `1 ≤ q_{1_C}(s, α)`.
  * A worklist attractor (hitting via Theorem 4.1, re-queuing through `aff`) collects the states
    that reach positive reward in `C` using safe actions.
  * Unattracted states are removed, and the removals are propagated by a second worklist (states
    left without a safe action).
  * This repeats until `C` is stable. The removal order and the attractor ranks are the
    certificates.
* **Proof** (`Impl/FinRefine.lean`). `Oracle.finCheck_spec`: for a correct, local oracle,
  `finCheck` returns `some b` with `b = true ↔ FiniteValue`; it never returns `none`.
  `SparseData.finCheck_spec` and `ervi_terminates_of_finCheck` specialize this to checked
  DRN models.

Timings: ≤ 7 ms on all Storm models above. On a generated 20 000-state model it takes 0.6 s
(finite) or 0.4 s (infinite). `SparseData.aff` is now built in one pass over the supports;
before, this step took 11 s at that size. The fuel of ERVI itself is unchanged.

## Building

```
lake exe cache get
lake build
```
