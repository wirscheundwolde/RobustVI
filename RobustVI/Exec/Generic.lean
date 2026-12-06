import RobustVI.Algorithm
import RobustVI.ERVI

/-!
# A verified executable implementation over `ℚ`

States are `Fin n`, actions `Fin m`. The implementation is parameterized by a rational oracle
for (O1), `calq x s α = q_x(s, α)`; the escape oracle (O2) is derived from (O1) as in
Theorem 4.1. If the oracle is correct for a robust MDP `M` (`RatOracle.Correct`), then

* `applyQ` computes exactly `𝒜` (`toR_applyQ`, from Theorem 4.2);
* every result of `erviQ ε fuel` is sound: `L ≤ V ≤ U` and `U - L ≤ ε` (`erviQ_sound`);
* `erviQ ε fuel` returns a result for all large enough `fuel` (`erviQ_terminates`).
-/

open Finset

namespace RobustVI

namespace Exec

variable {n m : ℕ}

/-- Tabulate a function so that it is evaluated once per argument. -/
def memo (f : Fin n → ℚ) : Fin n → ℚ :=
  let v := Vector.ofFn f
  fun i => v.get i

@[simp] lemma memo_eq (f : Fin n → ℚ) : memo f = f := by
  funext i; simp [memo]

/-- Tabulate a two-argument function. -/
def memo2 (f : Fin n → Fin m → ℚ) : Fin n → Fin m → ℚ :=
  let v := Vector.ofFn fun s => Vector.ofFn (f s)
  fun s a => (v.get s).get a

@[simp] lemma memo2_eq (f : Fin n → Fin m → ℚ) : memo2 f = f := by
  funext s a; simp [memo2]

/-- Casting a rational vector to a real one. -/
def toR (x : Fin n → ℚ) : Fin n → ℝ := fun s => (x s : ℝ)

@[simp] lemma toR_apply (x : Fin n → ℚ) (s : Fin n) : toR x s = (x s : ℝ) := rfl

/-- Rational rewards and an oracle for (O1). -/
structure RatOracle (n m : ℕ) where
  /-- State rewards. -/
  rq : Fin n → ℚ
  /-- Continuation values `q_x(s, α)`. -/
  calq : (Fin n → ℚ) → Fin n → Fin m → ℚ

namespace RatOracle

variable [NeZero m] (O : RatOracle n m)

/-- The oracle is correct for `M`. -/
def Correct (M : RMDP (Fin n) (Fin m)) : Prop :=
  (∀ s, M.r s = O.rq s) ∧ ∀ x s a, (O.calq x s a : ℝ) = M.q (toR x) s a

/-! ### Algorithm 1 -/

/-- `max_α f(α)`. -/
def maxQ (f : Fin m → ℚ) : ℚ := univ.sup' univ_nonempty f

/-- The robust Bellman operator. -/
def BQ (x : Fin n → ℚ) : Fin n → ℚ := memo fun s => O.rq s + maxQ (O.calq x s)

/-- `[s ∉ T]`. -/
def indicQ (T : Finset (Fin n)) (s : Fin n) : ℚ := if s ∈ T then 0 else 1

/-- (O2) via Theorem 4.1: does `s` `λ`-escape `T`? -/
def escB (q : Fin n → Fin m → ℚ) (lam : ℚ) (T : Finset (Fin n)) (s : Fin n) : Bool :=
  decide (∃ a, lam ≤ q s a ∧ 0 < O.calq (indicQ T) s a)

/-- Lines 7–8: promote the least escaping state until none escapes. -/
def sweepQ (q : Fin n → Fin m → ℚ) (lam : ℚ) (T : Finset (Fin n)) (v : Fin n → ℚ) :
    Fin n → ℚ :=
  if h : (T.filter fun s => O.escB q lam T s = true).Nonempty then
    sweepQ q lam (T.erase ((T.filter fun s => O.escB q lam T s = true).min' h))
      (Function.update v ((T.filter fun s => O.escB q lam T s = true).min' h) lam)
  else v
termination_by T.card
decreasing_by exact card_erase_lt_of_mem (mem_filter.1 (min'_mem _ h)).1

/-- Lines 2–4. -/
def initQ (q : Fin n → Fin m → ℚ) (s : Fin n) : ℚ :=
  if O.rq s = 0 then 0 else O.rq s + maxQ (q s)

/-- `Q_x`. -/
def QsetQ (q : Fin n → Fin m → ℚ) : Finset ℚ :=
  (univ.filter fun p : Fin n × Fin m => O.rq p.1 = 0).image fun p => q p.1 p.2

/-- `Q_x` in decreasing order (line 5). -/
def threshQ (q : Fin n → Fin m → ℚ) : List ℚ := ((O.QsetQ q).sort (· ≤ ·)).reverse

/-- Lines 6–8 for one threshold. -/
def roundQ (q : Fin n → Fin m → ℚ) (v : Fin n → ℚ) (lam : ℚ) : Fin n → ℚ :=
  O.sweepQ q lam (univ.filter fun s => O.rq s = 0 ∧ v s < lam) v

/-- **Algorithm 1** over `ℚ`. -/
def applyQ (x : Fin n → ℚ) : Fin n → ℚ :=
  let q := memo2 (O.calq x)
  memo ((O.threshQ q).foldl (O.roundQ q) (O.initQ q))

/-! ### Algorithm 2 (ERVI) -/

/-- `ε'` in round `j`. -/
def epsQ (ε : ℚ) (j : ℕ) : ℚ := ε / 2 ^ j

/-- Inner while loop (line 4), with fuel. -/
def innerQ (δ : ℚ) : ℕ → (Fin n → ℚ) → Option (Fin n → ℚ)
  | 0, _ => none
  | k + 1, L => if ∀ s, O.BQ L s - L s ≤ δ then some L else innerQ δ k (O.BQ L)

/-- For loop (lines 7–9): returns the first candidate with `𝒜(U) ≤ U`. -/
def forQ : ℕ → (Fin n → ℚ) → Option (Fin n → ℚ)
  | 0, _ => none
  | k + 1, U =>
    let A := O.applyQ U
    if ∀ s, A s ≤ U s then some U else forQ k (memo fun s => min (U s) (A s))

/-- The outer loop of ERVI, at most `k` more rounds, currently in round `j`. -/
def roundsQ (ε : ℚ) (fuel : ℕ) :
    ℕ → ℕ → (Fin n → ℚ) → Option ((Fin n → ℚ) × (Fin n → ℚ))
  | 0, _, _ => none
  | k + 1, j, L =>
    match O.innerQ (epsQ ε j) fuel L with
    | none => none
    | some L' =>
      match O.forQ ⌈1 / epsQ ε j⌉₊ (memo fun s => L' s + ε) with
      | some U => some (L', U)
      | none => roundsQ ε fuel k (j + 1) L'

/-- **Algorithm 2 (ERVI)** over `ℚ`, with a fuel bound on rounds and inner iterations. -/
def erviQ (ε : ℚ) (fuel : ℕ) : Option ((Fin n → ℚ) × (Fin n → ℚ)) :=
  O.roundsQ ε fuel fuel 0 fun _ => 0

/-! ### Correctness of Algorithm 1 -/

variable {O} {M : RMDP (Fin n) (Fin m)}

lemma cast_maxQ (f : Fin m → ℚ) :
    ((maxQ f : ℚ) : ℝ) = univ.sup' univ_nonempty fun a => (f a : ℝ) :=
  Finset.apply_sup'_eq_sup'_comp _ (fun q : ℚ => (q : ℝ)) fun a b => Rat.cast_max a b

lemma toR_BQ (hO : O.Correct M) (x : Fin n → ℚ) : toR (O.BQ x) = M.B (toR x) := by
  funext s
  simp only [toR_apply, BQ, memo_eq, Rat.cast_add, cast_maxQ, RMDP.B, hO.1 s, hO.2]

lemma toR_BQ_iter (hO : O.Correct M) (k : ℕ) : toR (O.BQ^[k] fun _ => 0) = M.Bi k := by
  induction k with
  | zero => funext s; simp [RMDP.Bi]
  | succ k ih =>
    show toR (O.BQ^[k + 1] fun _ => 0) = M.B^[k + 1] 0
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toR_BQ hO, ih]

lemma toR_indicQ (T : Finset (Fin n)) : toR (indicQ T) = RMDP.indic (↑T : Set (Fin n)) := by
  funext s; simp only [toR_apply, indicQ, RMDP.indic, Finset.mem_coe]; split_ifs <;> simp

lemma escB_iff (hO : O.Correct M) (x : Fin n → ℚ) (lam : ℚ) (T : Finset (Fin n)) (s : Fin n) :
    O.escB (O.calq x) lam T s = true ↔ M.Escapes (toR x) lam ↑T s := by
  rw [M.escapes_iff]
  simp only [escB, decide_eq_true_eq]
  refine exists_congr fun a => ?_
  rw [← hO.2, ← toR_indicQ, ← hO.2, Rat.cast_le, Rat.cast_pos]

lemma toR_update (v : Fin n → ℚ) (s : Fin n) (lam : ℚ) :
    toR (Function.update v s lam) = Function.update (toR v) s (lam : ℝ) := by
  funext t; by_cases h : t = s
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem sweepQ_run (hO : O.Correct M) (x : Fin n → ℚ) (lam : ℚ) :
    ∀ (T : Finset (Fin n)) (v : Fin n → ℚ),
      M.SweepRun (toR x) (lam : ℝ) T (toR v) (toR (O.sweepQ (O.calq x) lam T v)) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro v
  rw [sweepQ]
  split_ifs with h
  · have hmem := mem_filter.1 (min'_mem _ h)
    refine .step _ hmem.1 ((escB_iff hO x lam T _).1 hmem.2) ?_
    have := ih _ (erase_ssubset hmem.1)
      (Function.update v ((T.filter fun s => O.escB (O.calq x) lam T s = true).min' h) lam)
    rw [toR_update] at this
    convert this using 2
  · refine .done fun ⟨s, hs, he⟩ => h ⟨s, mem_filter.2 ⟨hs, (escB_iff hO x lam T s).2 he⟩⟩

theorem foldQ_run (hO : O.Correct M) (x : Fin n → ℚ) :
    ∀ (l : List ℚ) (v : Fin n → ℚ),
      M.FoldRun (toR x) (List.map (fun q : ℚ => (q : ℝ)) l) (toR v)
        (toR (l.foldl (O.roundQ (O.calq x)) v)) := by
  intro l
  induction l with
  | nil => intro v; exact .nil
  | cons lam l ih =>
    intro v
    refine .cons ?_ (ih _)
    have := sweepQ_run hO x lam (univ.filter fun s => O.rq s = 0 ∧ v s < lam) v
    convert this using 2
    all_goals first | rfl | simp [hO.1]

lemma toR_initQ (hO : O.Correct M) (x : Fin n → ℚ) :
    toR (O.initQ (O.calq x)) = M.initV (toR x) := by
  funext s
  simp only [toR_apply, initQ, RMDP.initV, hO.1 s, Rat.cast_eq_zero]
  split_ifs
  · simp
  · simp only [Rat.cast_add, cast_maxQ, RMDP.B, hO.1 s, hO.2]

/-- **Algorithm 1 over `ℚ` is correct:** it computes `𝒜` exactly. -/
theorem toR_applyQ (hO : O.Correct M) (x : Fin n → ℚ) : toR (O.applyQ x) = M.Aop (toR x) := by
  simp only [applyQ, memo_eq, memo2_eq]
  have hrun := foldQ_run hO x (O.threshQ (O.calq x)) (O.initQ (O.calq x))
  rw [toR_initQ hO] at hrun
  refine M.foldRun_list_eq _ ?_ (fun μ => ?_) hrun
  · rw [List.pairwise_map, threshQ, List.pairwise_reverse]
    exact ((sortedLT_sort _).pairwise).imp fun h => by exact_mod_cast h
  · simp only [List.mem_map, threshQ, List.mem_reverse, mem_sort, QsetQ, mem_image, mem_filter,
      mem_univ, true_and, RMDP.Qset, Prod.exists]
    constructor
    · rintro ⟨_, ⟨s, a, hs, rfl⟩, rfl⟩
      exact ⟨s, a, by rw [hO.1 s, hs, Rat.cast_zero], (hO.2 x s a).symm⟩
    · rintro ⟨s, a, hs, rfl⟩
      refine ⟨_, ⟨s, a, ?_, rfl⟩, hO.2 x s a⟩
      rw [hO.1 s] at hs; exact_mod_cast hs

lemma applyQ_le_iff (hO : O.Correct M) (U : Fin n → ℚ) :
    (∀ s, O.applyQ U s ≤ U s) ↔ M.Aop (toR U) ≤ toR U := by
  rw [← toR_applyQ hO]
  exact forall_congr' fun s => Rat.cast_le.symm

/-! ### Soundness of ERVI -/

lemma innerQ_spec (δ : ℚ) :
    ∀ k L L', O.innerQ δ k L = some L' → ∃ i, L' = O.BQ^[i] L := by
  intro k
  induction k with
  | zero => intro L L' h; simp [innerQ] at h
  | succ k ih =>
    intro L L' h
    simp only [innerQ] at h
    split_ifs at h
    · exact ⟨0, (Option.some.inj h).symm⟩
    · obtain ⟨i, hi⟩ := ih _ _ h
      exact ⟨i + 1, by rw [hi, Function.iterate_succ_apply]⟩

lemma toR_Adown (hO : O.Correct M) (U : Fin n → ℚ) :
    toR (memo fun s => min (U s) (O.applyQ U s)) = M.Adown (toR U) := by
  funext s
  simp [RMDP.Adown, ← toR_applyQ hO]

lemma forQ_check :
    ∀ k (U U' : Fin n → ℚ), O.forQ k U = some U' → ∀ s, O.applyQ U' s ≤ U' s := by
  intro k
  induction k with
  | zero => intro U U' h; simp [forQ] at h
  | succ k ih =>
    intro U U' h
    simp only [forQ] at h
    split_ifs at h with hc
    · cases h; exact hc
    · exact ih _ _ h

lemma forQ_le :
    ∀ k (U U' : Fin n → ℚ), O.forQ k U = some U' → ∀ s, U' s ≤ U s := by
  intro k
  induction k with
  | zero => intro U U' h; simp [forQ] at h
  | succ k ih =>
    intro U U' h s
    simp only [forQ] at h
    split_ifs at h with hc
    · cases h; exact le_rfl
    · exact (ih _ _ h s).trans (by simp)

lemma applyQ_nonneg (hO : O.Correct M) {U : Fin n → ℚ} (hU : ∀ s, 0 ≤ U s) (s : Fin n) :
    0 ≤ O.applyQ U s := by
  have h := M.Aop_nonneg (x := toR U) (fun t => by simpa using hU t) s
  rw [← toR_applyQ hO] at h
  simpa using h

lemma forQ_nonneg (hO : O.Correct M) :
    ∀ k (U U' : Fin n → ℚ), (∀ s, 0 ≤ U s) → O.forQ k U = some U' → ∀ s, 0 ≤ U' s := by
  intro k
  induction k with
  | zero => intro U U' _ h; simp [forQ] at h
  | succ k ih =>
    intro U U' hU h
    simp only [forQ] at h
    split_ifs at h with hc
    · cases h; exact hU
    · exact ih _ _ (fun s => by simpa using le_min (hU s) (applyQ_nonneg hO hU s)) h

lemma BQ_iter_nonneg (hO : O.Correct M) (i : ℕ) (s : Fin n) :
    0 ≤ (O.BQ^[i] fun _ => 0) s := by
  have h : (0 : Fin n → ℝ) ≤ M.Bi i := M.B_iterate_mono (Nat.zero_le i)
  have := h s
  rw [← toR_BQ_iter hO] at this
  simpa using this

lemma roundsQ_spec (hO : O.Correct M) {ε : ℚ} (hε : 0 < ε) (fuel : ℕ) :
    ∀ k j i0 (L' U : Fin n → ℚ), O.roundsQ ε fuel k j (O.BQ^[i0] fun _ => 0) = some (L', U) →
      (∃ i, L' = O.BQ^[i] fun _ => 0) ∧ (∀ s, O.applyQ U s ≤ U s) ∧
        (∀ s, U s ≤ L' s + ε) ∧ (∀ s, 0 ≤ U s) := by
  intro k
  induction k with
  | zero => intro j i0 L' U h; simp [roundsQ] at h
  | succ k ih =>
    intro j i0 L' U h
    simp only [roundsQ] at h
    rcases hin : O.innerQ (epsQ ε j) fuel (O.BQ^[i0] fun _ => 0) with _ | L1
    · rw [hin] at h; simp at h
    rw [hin] at h
    simp only at h
    obtain ⟨i1, hi1⟩ := innerQ_spec _ _ _ _ hin
    rw [← Function.iterate_add_apply] at hi1
    rcases hfor : O.forQ ⌈1 / epsQ ε j⌉₊ (memo fun s => L1 s + ε) with _ | U1
    · rw [hfor] at h
      rw [hi1] at h
      exact ih _ _ _ _ h
    · rw [hfor] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨_, hi1⟩, forQ_check _ _ _ hfor, fun s => by simpa using forQ_le _ _ _ hfor s,
        forQ_nonneg hO _ _ _ (fun s => ?_) hfor⟩
      have := BQ_iter_nonneg hO (i1 + i0) s
      rw [← hi1] at this
      simp only [memo_eq]; linarith

/-- **Soundness of ERVI over `ℚ`.** Any result satisfies `L ≤ V ≤ U` and `U - L ≤ ε`. -/
theorem erviQ_sound (hO : O.Correct M) {ε : ℚ} (hε : 0 < ε) {fuel : ℕ}
    {L U : Fin n → ℚ} (h : O.erviQ ε fuel = some (L, U)) (hV : M.FiniteValue) :
    toR L ≤ M.V ∧ M.V ≤ toR U ∧ ∀ s, U s - L s ≤ ε := by
  obtain ⟨⟨i, rfl⟩, hA, hle, hnn⟩ :=
    roundsQ_spec hO hε fuel fuel 0 0 L U (by simpa [erviQ] using h)
  refine ⟨?_, ?_, fun s => by linarith [hle s]⟩
  · rw [toR_BQ_iter hO]; exact RMDP.le_V hV i
  · exact RMDP.V_le_of_Aop_le (fun s => by simpa using hnn s) ((applyQ_le_iff hO U).1 hA)

/-! ### Termination of ERVI -/

lemma toR_epsQ (ε : ℚ) (j : ℕ) : ((epsQ ε j : ℚ) : ℝ) = RMDP.epsR (ε : ℝ) j := by
  simp [epsQ, RMDP.epsR]

lemma ceil_epsQ (ε : ℚ) (j : ℕ) : ⌈1 / epsQ ε j⌉₊ = ⌈1 / RMDP.epsR (ε : ℝ) j⌉₊ := by
  have h : ((1 / epsQ ε j : ℚ) : ℝ) = 1 / RMDP.epsR (ε : ℝ) j := by
    rw [Rat.cast_div, Rat.cast_one, toR_epsQ]
  rw [← h, ← Int.ceil_toNat, ← Int.ceil_toNat, Rat.ceil_cast]

lemma BQ_cond_iff (hO : O.Correct M) (δ : ℚ) (p : ℕ) :
    (∀ s, O.BQ (O.BQ^[p] fun _ => 0) s - (O.BQ^[p] fun _ => 0) s ≤ δ) ↔
      ∀ s, M.B (M.Bi p) s - M.Bi p s ≤ δ := by
  rw [← toR_BQ_iter hO, ← toR_BQ hO]
  refine forall_congr' fun s => ?_
  rw [toR_apply, toR_apply, ← Rat.cast_sub, Rat.cast_le]

lemma innerQ_sim (hO : O.Correct M) (δ : ℚ) :
    ∀ k p, (∃ k', p ≤ k' ∧ ∀ s, M.B (M.Bi k') s - M.Bi k' s ≤ δ) →
      M.innerLoop (δ : ℝ) p < p + k →
      O.innerQ δ k (O.BQ^[p] fun _ => 0) = some (O.BQ^[M.innerLoop δ p] fun _ => 0) := by
  intro k
  induction k with
  | zero => intro p _ h; have := RMDP.innerLoop_ge (M := M) (δ : ℝ) p; omega
  | succ k ih =>
    intro p hex hlt
    obtain ⟨h1, h2⟩ := RMDP.innerLoop_step hex
    simp only [innerQ]
    split_ifs with hc
    · rw [h1 ((BQ_cond_iff hO δ p).1 hc)]
    · have hnc : ¬ ∀ s, M.B (M.Bi p) s - M.Bi p s ≤ δ := fun h => hc ((BQ_cond_iff hO δ p).2 h)
      rw [h2 hnc, ← Function.iterate_succ_apply' O.BQ]
      refine ih (p + 1) ?_ (by rw [← h2 hnc]; omega)
      obtain ⟨k', hk', hc'⟩ := hex
      refine ⟨k', ?_, hc'⟩
      rcases hk'.lt_or_eq with h | h
      · exact h
      · exact absurd (h ▸ hc') hnc

lemma forQ_sim (hO : O.Correct M) :
    ∀ k (U : Fin n → ℚ), (∃ i < k, M.Aop (M.Uit (toR U) i) ≤ M.Uit (toR U) i) →
      (O.forQ k U).isSome := by
  intro k
  induction k with
  | zero => rintro U ⟨i, hi, -⟩; omega
  | succ k ih =>
    rintro U ⟨i, hi, hA⟩
    simp only [forQ]
    split_ifs with hc
    · rfl
    · apply ih
      cases i with
      | zero => exact absurd ((applyQ_le_iff hO U).2 (by simpa [RMDP.Uit] using hA)) hc
      | succ i =>
        refine ⟨i, by omega, ?_⟩
        rw [toR_Adown hO]
        simpa [RMDP.Uit, Function.iterate_succ_apply] using hA

variable (M) in
/-- The number of Bellman iterations at the start of round `j`. -/
noncomputable def prevIdx (ε : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => M.mIdx ε j

lemma mIdx_eq (ε : ℝ) (j : ℕ) : M.mIdx ε j = M.innerLoop (RMDP.epsR ε j) (prevIdx M ε j) := by
  cases j <;> rfl

/-- **Termination of ERVI over `ℚ`:** with enough fuel, `erviQ` returns a result. -/
theorem erviQ_terminates (hO : O.Correct M) (hV : M.FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (O.erviQ ε fuel).isSome := by
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨js, is, hret⟩ := RMDP.ervi_terminates hV hεR
  set F := M.mIdx ε js + js + 1
  have key : ∀ k j, j ≤ js → js < j + k →
      (O.roundsQ ε F k j (O.BQ^[prevIdx M ε j] fun _ => 0)).isSome := by
    intro k
    induction k with
    | zero => intro j hj hk; omega
    | succ k ih =>
      intro j hj hk
      have hpos : 0 < RMDP.epsR (ε : ℝ) j := by unfold RMDP.epsR; positivity
      have hin : O.innerQ (epsQ ε j) F (O.BQ^[prevIdx M ε j] fun _ => 0) =
          some (O.BQ^[M.mIdx ε j] fun _ => 0) := by
        have h := innerQ_sim hO (epsQ ε j) F (prevIdx M ε j)
          (by rw [toR_epsQ]; exact RMDP.innerLoop_exists hV hpos _)
          (by
            rw [toR_epsQ, ← mIdx_eq]
            have := RMDP.mIdx_mono (M := M) (ε : ℝ) hj
            omega)
        rwa [toR_epsQ, ← mIdx_eq] at h
      simp only [roundsQ, hin]
      rcases hfor : O.forQ ⌈1 / epsQ ε j⌉₊
          (memo fun s => (O.BQ^[M.mIdx ε j] fun _ => 0) s + ε) with _ | U
      · simp only
        rcases hj.lt_or_eq with hlt | heq
        · exact ih (j + 1) hlt (by omega)
        · subst heq
          exfalso
          have hU0 : toR (memo fun s => (O.BQ^[M.mIdx ε j] fun _ => 0) s + ε) =
              fun s => M.Lr ε j s + ε := by
            funext s; simp [RMDP.Lr, ← toR_BQ_iter hO]
          have hlt : is < ⌈1 / epsQ ε j⌉₊ := by rw [ceil_epsQ]; exact hret.1
          have := forQ_sim hO _ _ ⟨is, hlt, by rw [hU0]; exact hret.2⟩
          rw [hfor] at this
          simp at this
      · simp
  exact ⟨F, by simpa [erviQ, prevIdx] using key F 0 (Nat.zero_le _) (by omega)⟩

end RatOracle

end Exec

end RobustVI
