import RobustVI.Basic

/-!
# Escape Robust Value Iteration (Section 5)

* Lemma D.1: `𝒜` is nonexpansive.
* Lemmas D.2, D.3: the iterates of `𝒜↓(x) = min(x, 𝒜(x))` from `U ≥ V` converge to `V`.
* Algorithm 2 (ERVI) and Theorem 5.1: it terminates with sound bounds `L ≤ V ≤ U`,
  `U - L ≤ ε` (we prove the gap bound at every state, in particular at `s_I`).
-/

open Finset Filter

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RobustVI

variable {S Act : Type*} [Fintype S] [Fintype Act] [Nonempty Act]

namespace RMDP

variable {M : RMDP S Act}

/-! ### Nonexpansiveness -/

variable (M) in
lemma Aop_le_add {x y : S → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ s, y s ≤ x s + d) (s : S) :
    M.Aop y s ≤ M.Aop x s + d := by
  by_cases hs : s ∈ M.Z
  · by_contra hlt; push Not at hlt
    set c := (M.Aop x s + d + M.Aop y s) / 2
    have hA := M.Aop_nonneg_of_Z x hs
    have hlam : 0 < c - d := by simp only [c]; linarith
    have h1 : s ∈ M.trapSet x (c - d) := (M.mem_trapSet_iff hs hlam).2 (by simp only [c]; linarith)
    have h2 := M.subset_trapSet ((M.trapSet_isTrap x (c - d)).shift M h) h1
    rw [sub_add_cancel] at h2
    have := (M.mem_trapSet_iff hs (by linarith)).1 h2
    simp only [c] at this; linarith
  · rw [Aop_of_not_Z M hs, Aop_of_not_Z M hs]; exact M.B_le_add h s

/-- **Lemma D.1.** `𝒜` is nonexpansive in the sup-norm. -/
theorem Aop_nonexpansive {x y : S → ℝ} {d : ℝ} (h : ∀ s, |x s - y s| ≤ d) (s : S) :
    |M.Aop x s - M.Aop y s| ≤ d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (h s)
  have h1 : ∀ s, y s ≤ x s + d := fun s => by linarith [(abs_sub_le_iff.1 (h s)).2]
  have h2 : ∀ s, x s ≤ y s + d := fun s => by linarith [(abs_sub_le_iff.1 (h s)).1]
  rw [abs_sub_le_iff]
  constructor <;> linarith [Aop_le_add M hd h1 s, Aop_le_add M hd h2 s]

/-! ### The operator `𝒜↓` and its iterates -/

variable (M) in
/-- `𝒜↓(x) = min(x, 𝒜(x))` (line 9 of Algorithm 2). -/
def Adown (x : S → ℝ) (s : S) : ℝ := min (x s) (M.Aop x s)

lemma Adown_le (x : S → ℝ) : M.Adown x ≤ x := fun _ => min_le_left _ _

lemma Adown_mono : Monotone M.Adown := fun _ _ h s =>
  min_le_min (h s) (M.Aop_mono h s)

lemma Adown_nonneg {x : S → ℝ} (hx : 0 ≤ x) : 0 ≤ M.Adown x := fun s =>
  le_min (hx s) (M.Aop_nonneg hx s)

lemma Adown_le_add {x y : S → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ s, y s ≤ x s + d) (s : S) :
    M.Adown y s ≤ M.Adown x s + d := by
  unfold Adown
  rw [← min_add_add_right]
  exact min_le_min (h s) (Aop_le_add M hd h s)

variable (M) in
/-- `U_i := 𝒜↓ⁱ(U)`. -/
def Uit (U : S → ℝ) (n : ℕ) : S → ℝ := M.Adown^[n] U

lemma Uit_succ (U : S → ℝ) (n : ℕ) : M.Uit U (n + 1) = M.Adown (M.Uit U n) :=
  Function.iterate_succ_apply' _ _ _

lemma Uit_anti (U : S → ℝ) : Antitone (M.Uit U) :=
  antitone_nat_of_succ_le fun n => by rw [Uit_succ]; exact Adown_le _

lemma Uit_mono {U U' : S → ℝ} (h : U ≤ U') (n : ℕ) : M.Uit U n ≤ M.Uit U' n :=
  Adown_mono.iterate n h

lemma Adown_V (hV : M.FiniteValue) : M.Adown M.V = M.V := by
  funext s; simp [Adown, Aop_V hV]

lemma V_le_Uit (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) (n : ℕ) : M.V ≤ M.Uit U n := by
  have := Uit_mono (M := M) hU n
  have hVV : M.Uit M.V n = M.V := by
    unfold Uit; exact Function.iterate_fixed (Adown_V hV) n
  rwa [hVV] at this

variable (M) in
/-- `U_∞ := lim_i U_i`. -/
def Uinf (U : S → ℝ) (s : S) : ℝ := ⨅ n, M.Uit U n s

lemma bdd_Uit (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) (s : S) :
    BddBelow (Set.range fun n => M.Uit U n s) :=
  ⟨M.V s, by rintro _ ⟨n, rfl⟩; exact V_le_Uit hV hU n s⟩

lemma Uinf_le (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) (n : ℕ) :
    M.Uinf U ≤ M.Uit U n := fun s => ciInf_le (bdd_Uit hV hU s) n

lemma V_le_Uinf (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) : M.V ≤ M.Uinf U :=
  fun s => le_ciInf fun n => V_le_Uit hV hU n s

lemma exists_Uit_close (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ s, M.Uit U n s < M.Uinf U s + ε := by
  have h : ∀ s, ∀ᶠ n in atTop, M.Uit U n s < M.Uinf U s + ε := fun s => by
    have ht := tendsto_atTop_ciInf (fun m n h => Uit_anti U h s) (bdd_Uit hV hU s)
    exact (tendsto_order.1 ht).2 _ (by show M.Uinf U s < _; linarith)
  exact (eventually_all.2 h).exists

/-- **Lemma D.2.** `U_∞ = 𝒜↓(U_∞)`. -/
theorem Uinf_fixed (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) :
    M.Uinf U = M.Adown (M.Uinf U) := by
  funext s
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_Uit_close hV hU hε
    calc M.Uinf U s ≤ M.Uit U (n + 1) s := Uinf_le hV hU _ s
      _ = M.Adown (M.Uit U n) s := by rw [Uit_succ]
      _ ≤ _ := Adown_le_add hε.le (fun t => (hn t).le) s
  · refine le_ciInf fun n => ?_
    calc M.Adown (M.Uinf U) s ≤ M.Adown (M.Uit U n) s := Adown_mono (Uinf_le hV hU n) s
      _ = M.Uit U (n + 1) s := by rw [Uit_succ]
      _ ≤ M.Uit U n s := Uit_anti U (Nat.le_succ n) s

/-- **Lemma D.3.** If `V ≤ U` then `U_∞ = V`. -/
theorem Uinf_eq_V (hV : M.FiniteValue) {U : S → ℝ} (hU : M.V ≤ U) : M.Uinf U = M.V := by
  refine le_antisymm ?_ (V_le_Uinf hV hU)
  have hnn : 0 ≤ M.Uinf U := (V_nonneg hV).trans (V_le_Uinf hV hU)
  refine le_V_of_le_Aop hV hnn fun s => ?_
  have := congrFun (Uinf_fixed hV hU) s
  rw [this]; exact min_le_right _ _

/-- Park induction: a nonnegative pre-fixed point of `𝒜` bounds `V`. -/
theorem V_le_of_Aop_le {U : S → ℝ} (hU : 0 ≤ U) (h : M.Aop U ≤ U) :
    M.V ≤ U := by
  have : ∀ n, M.Aop^[n] 0 ≤ U := fun n => by
    induction n with
    | zero => exact hU
    | succ n ih => rw [Function.iterate_succ_apply']; exact (M.Aop_mono ih).trans h
  intro s
  exact ciSup_le fun n => by rw [← M.Aop_iterate_eq]; exact this n s

/-! ### Algorithm 2 (ERVI) -/

variable (M)

/-- `ℬᵏ(0)`. -/
abbrev Bi (k : ℕ) : S → ℝ := M.B^[k] 0

/-- Inner while loop (line 4) started at `L = ℬᵖ(0)`: the first `k ≥ p` with
`ℬ(ℬᵏ(0)) - ℬᵏ(0) ≤ δ` everywhere. -/
def innerLoop (δ : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ k, p ≤ k ∧ ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ δ then Nat.find h else p

/-- `ε'` in round `j`. -/
def epsR (ε : ℝ) (j : ℕ) : ℝ := ε / 2 ^ j

/-- Number of Bellman iterations performed when round `j` reaches line 6. -/
def mIdx (ε : ℝ) : ℕ → ℕ
  | 0 => M.innerLoop (epsR ε 0) 0
  | j + 1 => M.innerLoop (epsR ε (j + 1)) (mIdx ε j)

/-- The lower bound `L` in round `j`. -/
def Lr (ε : ℝ) (j : ℕ) : S → ℝ := M.Bi (M.mIdx ε j)

/-- The candidate `U` in iteration `i` of the for-loop of round `j`. -/
def Ur (ε : ℝ) (j i : ℕ) : S → ℝ := M.Uit (fun s => M.Lr ε j s + ε) i

/-- ERVI returns in round `j`, for-loop iteration `i`. -/
def Returns (ε : ℝ) (j i : ℕ) : Prop :=
  i < ⌈1 / epsR ε j⌉₊ ∧ M.Aop (M.Ur ε j i) ≤ M.Ur ε j i

/-- **Algorithm 2 (ERVI).** Its output is the first return point in execution order
(lexicographically least `(j, i)`), or `none` if it does not terminate. -/
def ervi (ε : ℝ) : Option ((S → ℝ) × (S → ℝ)) :=
  if h : ∃ j i, M.Returns ε j i then
    some (M.Lr ε (Nat.find h), M.Ur ε (Nat.find h) (Nat.find (Nat.find_spec h)))
  else none

variable {M}

lemma innerLoop_ge (δ : ℝ) (p : ℕ) : p ≤ M.innerLoop δ p := by
  unfold innerLoop; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

lemma innerLoop_exists (hV : M.FiniteValue) {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ∃ k, p ≤ k ∧ ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ δ := by
  obtain ⟨N, hN⟩ := exists_close hV hδ
  refine ⟨max p N, le_max_left _ _, fun s => ?_⟩
  have h1 : M.B (M.Bi (max p N)) s ≤ M.V s := by
    rw [← Function.iterate_succ_apply' M.B]; exact le_V hV _ s
  have h2 : M.Bi N s ≤ M.Bi (max p N) s := M.B_iterate_mono (le_max_right p N) s
  linarith [hN s]

lemma innerLoop_spec (hV : M.FiniteValue) {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ∀ s, M.B (M.Bi (M.innerLoop δ p)) s - M.Bi (M.innerLoop δ p) s ≤ δ := by
  have h := innerLoop_exists hV hδ p
  unfold innerLoop; rw [dite_eq_left h]; exact (Nat.find_spec h).2

/-- One step of the inner while loop. -/
lemma innerLoop_step {δ : ℝ} {p : ℕ} (h : ∃ k, p ≤ k ∧ ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ δ) :
    ((∀ s, M.B (M.Bi p) s - M.Bi p s ≤ δ) → M.innerLoop δ p = p) ∧
    (¬ (∀ s, M.B (M.Bi p) s - M.Bi p s ≤ δ) → M.innerLoop δ p = M.innerLoop δ (p + 1)) := by
  constructor
  · intro hp
    unfold innerLoop; rw [dite_eq_left h]
    exact le_antisymm (Nat.find_min' h ⟨le_rfl, hp⟩) (Nat.find_spec h).1
  · intro hp
    have h' : ∃ k, p + 1 ≤ k ∧ ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ δ := by
      obtain ⟨k, hk, hc⟩ := h
      refine ⟨k, ?_, hc⟩
      rcases hk.lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hc) hp
    unfold innerLoop; rw [dite_eq_left h, dite_eq_left h']
    apply le_antisymm
    · exact Nat.find_min' h ⟨(Nat.find_spec h').1.trans' (Nat.le_succ p), (Nat.find_spec h').2⟩
    · refine Nat.find_min' h' ⟨?_, (Nat.find_spec h).2⟩
      rcases (Nat.find_spec h).1.lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ (Nat.find_spec h).2) hp

lemma mIdx_mono (ε : ℝ) : Monotone (M.mIdx ε) :=
  monotone_nat_of_le_succ fun _ => innerLoop_ge _ _

lemma Lr_le_V (hV : M.FiniteValue) (ε : ℝ) (j : ℕ) : M.Lr ε j ≤ M.V := le_V hV _

lemma Lr_nonneg (ε : ℝ) (j : ℕ) : 0 ≤ M.Lr ε j :=
  M.B_iterate_mono (Nat.zero_le _)

lemma Ur_nonneg {ε : ℝ} (hε : 0 < ε) (j i : ℕ) : 0 ≤ M.Ur ε j i := by
  unfold Ur Uit
  induction i with
  | zero =>
    intro s
    have h0 : 0 ≤ M.Lr ε j s := Lr_nonneg ε j s
    simp; linarith
  | succ i ih => rw [Function.iterate_succ_apply']; exact Adown_nonneg ih

/-- Soundness of any return point. -/
theorem returns_sound (hV : M.FiniteValue) {ε : ℝ} (hε : 0 < ε) {j i : ℕ}
    (h : M.Returns ε j i) :
    M.Lr ε j ≤ M.V ∧ M.V ≤ M.Ur ε j i ∧ ∀ s, M.Ur ε j i s - M.Lr ε j s ≤ ε := by
  refine ⟨Lr_le_V hV ε j, V_le_of_Aop_le (Ur_nonneg hε j i) h.2, fun s => ?_⟩
  have := Uit_anti (M := M) (fun s => M.Lr ε j s + ε) (Nat.zero_le i) s
  simp only [Ur, Uit, Function.iterate_zero, id] at this ⊢
  linarith

lemma eventually_epsR_lt (ε : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ j in atTop, epsR ε j < g := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε / g) (by norm_num : (1 : ℝ) < 2)
  refine eventually_atTop.2 ⟨n, fun j hj => ?_⟩
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  unfold epsR
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hg] at hn
  nlinarith

/-- Eventually the lower bound is within `ε/2` of `V`. -/
lemma exists_Lr_close (hV : M.FiniteValue) {ε : ℝ} (hε : 0 < ε) :
    ∃ j0, ∀ j ≥ j0, ∀ s, M.V s ≤ M.Lr ε j s + ε / 2 := by
  obtain ⟨N0, hN0⟩ := exists_close hV (half_pos hε)
  have hmonoL : ∀ j j', j ≤ j' → M.Lr ε j ≤ M.Lr ε j' := fun j j' h =>
    M.B_iterate_mono (mIdx_mono ε h)
  suffices ∃ j0, ∀ s, M.V s ≤ M.Lr ε j0 s + ε / 2 by
    obtain ⟨j0, h⟩ := this
    exact ⟨j0, fun j hj s => (h s).trans (by linarith [hmonoL j0 j hj s])⟩
  by_cases hbig : ∃ j, N0 ≤ M.mIdx ε j
  · obtain ⟨j, hj⟩ := hbig
    refine ⟨j, fun s => (hN0 s).trans ?_⟩
    have h2 : M.Bi N0 s ≤ M.Lr ε j s := M.B_iterate_mono hj s
    linarith
  push Not at hbig
  -- For each `k < N0`, eventually `ε_j` is below the positive gap at `k`, if any.
  have hk : ∀ k ∈ range N0, ∀ᶠ j in atTop,
      (∀ s, M.B (M.Bi k) s - M.Bi k s ≤ epsR ε j) → ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ 0 := by
    intro k _
    by_cases hpos : ∃ s, 0 < M.B (M.Bi k) s - M.Bi k s
    · obtain ⟨s, hs⟩ := hpos
      exact (eventually_epsR_lt ε hs).mono fun j hj h => absurd (h s) (not_le.2 hj)
    · push Not at hpos; exact Eventually.of_forall fun _ _ => hpos
  obtain ⟨j, hj⟩ := ((eventually_all_finset _).2 hk).exists
  set k := M.mIdx ε j
  have hkspec : ∀ s, M.B (M.Bi k) s - M.Bi k s ≤ epsR ε j := by
    cases j with
    | zero => exact innerLoop_spec hV (by unfold epsR; positivity) 0
    | succ j => exact innerLoop_spec hV (by unfold epsR; positivity) _
  have hfix : M.B (M.Bi k) = M.Bi k := by
    funext s
    have h1 := hj k (mem_range.2 (hbig j)) hkspec s
    have h2 : M.Bi k s ≤ M.B (M.Bi k) s := by
      rw [← Function.iterate_succ_apply' M.B]; exact M.B_iterate_mono (Nat.le_succ k) s
    linarith
  refine ⟨j, fun s => ?_⟩
  have : M.V s ≤ M.Lr ε j s := ciSup_le fun n => by
    have hstab : ∀ m, M.Bi (k + m) = M.Bi k := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        show M.B^[k + m + 1] 0 = _
        rw [Function.iterate_succ_apply']; exact (congrArg M.B ih).trans hfix
    calc (M.B^[n] 0) s ≤ M.Bi (k + n) s := M.B_iterate_mono (Nat.le_add_left n k) s
      _ = M.Lr ε j s := by rw [hstab]; rfl
  linarith

/-- Termination of ERVI: some round returns. -/
theorem ervi_terminates (hV : M.FiniteValue) {ε : ℝ} (hε : 0 < ε) : ∃ j i, M.Returns ε j i := by
  obtain ⟨j0, hj0⟩ := exists_Lr_close hV hε
  set W := M.Uit (fun s => M.V s + ε)
  have hVW : M.V ≤ fun s => M.V s + ε := fun s => by linarith
  obtain ⟨n, hn⟩ := exists_Uit_close hV hVW (half_pos hε)
  rw [Uinf_eq_V hV hVW] at hn
  obtain ⟨j, hj⟩ := ((eventually_ge_atTop j0).and
    (eventually_epsR_lt ε (show (0 : ℝ) < 1 / (n + 1) by positivity))).exists
  refine ⟨j, n, ?_, fun s => ?_⟩
  · have hpos : 0 < epsR ε j := by unfold epsR; positivity
    have : (n : ℝ) + 1 < 1 / epsR ε j := by
      rw [lt_div_iff₀ hpos]; rw [lt_div_iff₀ (by positivity)] at hj
      linarith [hj.2]
    exact Nat.lt_ceil.2 (by linarith)
  set U0 : S → ℝ := fun s => M.Lr ε j s + ε
  have hU0W : U0 ≤ fun s => M.V s + ε := fun s => by
    simp only [U0]; linarith [Lr_le_V hV ε j s]
  have hUn : M.Ur ε j n s < U0 s := by
    have := Uit_mono (M := M) hU0W n s
    have := hn s
    have := hj0 j hj.1 s
    simp only [Ur, U0] at *; linarith
  -- some step strictly decreases at `s`
  have hstep : ∃ i < n, M.Ur ε j (i + 1) s < M.Ur ε j i s := by
    by_contra hno; push Not at hno
    have : ∀ i ≤ n, M.Ur ε j i s = U0 s := fun i => by
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        exact le_antisymm (by rw [← ih (by omega)]; exact Uit_anti _ (Nat.le_succ i) s)
          (by rw [← ih (by omega)]; exact hno i (by omega))
    linarith [this n le_rfl]
  obtain ⟨i, hi, hlt⟩ := hstep
  have hAi : M.Aop (M.Ur ε j i) s ≤ M.Ur ε j i s := by
    have : M.Ur ε j (i + 1) s = min (M.Ur ε j i s) (M.Aop (M.Ur ε j i) s) := by
      simp only [Ur]; rw [Uit_succ]; rfl
    rw [this] at hlt
    exact (min_lt_iff.1 hlt).resolve_left (lt_irrefl _) |>.le
  -- once `𝒜(U_i)(s) ≤ U_i(s)` it stays so
  have hprop : ∀ m, M.Aop (M.Ur ε j (i + m)) s ≤ M.Ur ε j (i + m) s := fun m => by
    induction m with
    | zero => exact hAi
    | succ m ih =>
      have heq : M.Ur ε j (i + m + 1) s = M.Aop (M.Ur ε j (i + m)) s := by
        simp only [Ur]; rw [Uit_succ]; exact min_eq_right ih
      rw [← add_assoc, heq]
      exact M.Aop_mono (Uit_anti _ (Nat.le_succ _)) s
  have := hprop (n - i)
  rwa [Nat.add_sub_cancel' hi.le] at this
/-- **Theorem 5.1.** ERVI terminates and returns `L, U` with `L ≤ V ≤ U` and `U - L ≤ ε`. -/
theorem ervi_correct (hV : M.FiniteValue) {ε : ℝ} (hε : 0 < ε) :
    ∃ L U, M.ervi ε = some (L, U) ∧ L ≤ M.V ∧ M.V ≤ U ∧ ∀ s, U s - L s ≤ ε := by
  have hex := ervi_terminates hV hε
  refine ⟨_, _, dite_eq_left hex, returns_sound hV hε (Nat.find_spec (Nat.find_spec hex))⟩

end RMDP

end RobustVI
