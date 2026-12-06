import Mathlib

/-!
# Robust MDPs, the robust Bellman operator, and the sound operator `𝒜`

Formalizes Sections 2 and 3 of *Solving Undiscounted Robust MDPs with General Uncertainty Sets*.

Value vectors are functions `S → ℝ`; the paper's domain `ℝ≥0^S` appears as hypotheses `0 ≤ x`.
-/

open Finset

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RobustVI

variable {S Act : Type*} [Fintype S]

/-- Discrete probability distributions on `S`. -/
def IsDist (δ : S → ℝ) : Prop := (∀ s, 0 ≤ δ s) ∧ ∑ s, δ s = 1

/-- Support of a distribution. -/
def supp (δ : S → ℝ) : Set S := {s | δ s ≠ 0}

/-- Function-distribution expectation `𝔼_{s ∼ δ}[x(s)]`. -/
def ex (δ x : S → ℝ) : ℝ := ∑ s, δ s * x s

/-- A robust MDP (Def. 2.1) with compact, nonempty uncertainty sets.
The initial state is irrelevant for the results formalized here. -/
structure RMDP (S Act : Type*) [Fintype S] where
  /-- Uncertainty sets `𝒫(s, α)`. -/
  P : S → Act → Set (S → ℝ)
  /-- State reward. -/
  r : S → ℝ
  r_nonneg : ∀ s, 0 ≤ r s
  P_dist : ∀ s a, ∀ δ ∈ P s a, IsDist δ
  P_nonempty : ∀ s a, (P s a).Nonempty
  P_compact : ∀ s a, IsCompact (P s a)

/-! ### Expectations -/

section ex

variable {δ x y : S → ℝ}

lemma continuous_ex (x : S → ℝ) : Continuous fun δ : S → ℝ => ex δ x :=
  continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const

lemma ex_mono (hδ : IsDist δ) (h : ∀ s, x s ≤ y s) : ex δ x ≤ ex δ y :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hδ.1 s)

lemma ex_const (hδ : IsDist δ) (c : ℝ) : ex δ (fun _ => c) = c := by
  simp [ex, ← sum_mul, hδ.2]

lemma ex_add_const (hδ : IsDist δ) (c : ℝ) : ex δ (fun s => x s + c) = ex δ x + c := by
  simp only [ex, mul_add, sum_add_distrib]
  rw [← sum_mul, hδ.2, one_mul]

lemma ex_le_add (hδ : IsDist δ) {d : ℝ} (h : ∀ s, x s ≤ y s + d) : ex δ x ≤ ex δ y + d :=
  (ex_mono hδ h).trans (ex_add_const hδ d).le

lemma ex_nonneg (hδ : IsDist δ) (hx : 0 ≤ x) : 0 ≤ ex δ x :=
  sum_nonneg fun s _ => mul_nonneg (hδ.1 s) (hx s)

lemma le_ex_of_supp (hδ : IsDist δ) {c : ℝ} (h : ∀ s ∈ supp δ, c ≤ x s) : c ≤ ex δ x := by
  have : ∀ s, δ s * c ≤ δ s * x s := fun s => by
    by_cases hs : δ s = 0
    · simp [hs]
    · exact mul_le_mul_of_nonneg_left (h s hs) (hδ.1 s)
  calc c = ∑ s, δ s * c := by rw [← sum_mul, hδ.2, one_mul]
    _ ≤ _ := sum_le_sum fun s _ => this s

lemma ex_lt_of_supp (hδ : IsDist δ) {c : ℝ} (h : ∀ s ∈ supp δ, x s < c) : ex δ x < c := by
  obtain ⟨s0, hs0⟩ : ∃ s, δ s ≠ 0 := by
    by_contra h0; push Not at h0; have := hδ.2; simp [h0] at this
  have hle : ∀ s, δ s * x s ≤ δ s * c := fun s => by
    by_cases hs : δ s = 0
    · simp [hs]
    · exact mul_le_mul_of_nonneg_left (h s hs).le (hδ.1 s)
  have hlt : δ s0 * x s0 < δ s0 * c :=
    mul_lt_mul_of_pos_left (h s0 hs0) (lt_of_le_of_ne (hδ.1 s0) (Ne.symm hs0))
  calc ex δ x < ∑ s, δ s * c := sum_lt_sum (fun s _ => hle s) ⟨s0, mem_univ _, hlt⟩
    _ = c := by rw [← sum_mul, hδ.2, one_mul]

/-- If `f ≤ c` on the support and the expectation reaches `c`, then `f = c` on the support. -/
lemma eq_on_supp_of_le (hδ : IsDist δ) {f : S → ℝ} {c : ℝ} (hf : ∀ s ∈ supp δ, f s ≤ c)
    (he : c ≤ ex δ f) : ∀ s ∈ supp δ, f s = c := by
  have hnn : ∀ s, 0 ≤ δ s * (c - f s) := fun s => by
    by_cases hs : δ s = 0
    · simp [hs]
    · exact mul_nonneg (hδ.1 s) (sub_nonneg.2 (hf s hs))
  have hsum : ∑ s, δ s * (c - f s) = 0 := by
    have h1 : ∑ s, δ s * (c - f s) = c - ex δ f := by
      simp only [ex, mul_sub, sum_sub_distrib]
      rw [← sum_mul, hδ.2, one_mul]
    have h2 : 0 ≤ ∑ s, δ s * (c - f s) := sum_nonneg fun s _ => hnn s
    linarith
  intro s hs
  have := (sum_eq_zero_iff_of_nonneg fun s _ => hnn s).1 hsum s (mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hs
  · linarith

/-- If `c ≤ f` on the support and the expectation is at most `c`, then `f = c` there. -/
lemma eq_on_supp_of_ge (hδ : IsDist δ) {f : S → ℝ} {c : ℝ} (hf : ∀ s ∈ supp δ, c ≤ f s)
    (he : ex δ f ≤ c) : ∀ s ∈ supp δ, f s = c := by
  have := eq_on_supp_of_le hδ (f := fun s => -f s) (c := -c) (fun s hs => neg_le_neg (hf s hs))
    (by simp only [ex, mul_neg, sum_neg_distrib]; exact neg_le_neg he)
  intro s hs; linarith [this s hs]

end ex

namespace RMDP

variable (M : RMDP S Act)

/-! ### Continuation values and the robust Bellman operator -/

/-- Continuation value `q_x(s, α) = inf_{δ ∈ 𝒫(s,α)} 𝔼_δ[x]`. -/
def q (x : S → ℝ) (s : S) (a : Act) : ℝ := sInf ((fun δ => ex δ x) '' M.P s a)

lemma exists_min (x : S → ℝ) (s : S) (a : Act) :
    ∃ δ ∈ M.P s a, ex δ x = M.q x s a ∧ ∀ δ' ∈ M.P s a, ex δ x ≤ ex δ' x := by
  obtain ⟨δ, hδ, hmin⟩ :=
    (M.P_compact s a).exists_isMinOn (M.P_nonempty s a) (continuous_ex x).continuousOn
  have hmin' : ∀ δ' ∈ M.P s a, ex δ x ≤ ex δ' x := fun δ' h => isMinOn_iff.1 hmin δ' h
  refine ⟨δ, hδ, ?_, hmin'⟩
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨δ, hδ, rfl⟩, by rintro _ ⟨δ', h, rfl⟩; exact hmin' δ' h⟩

lemma q_le {x : S → ℝ} {s : S} {a : Act} {δ : S → ℝ} (hδ : δ ∈ M.P s a) :
    M.q x s a ≤ ex δ x := by
  obtain ⟨δ0, h0, he, hmin⟩ := M.exists_min x s a
  rw [← he]; exact hmin δ hδ

lemma q_le_add {x y : S → ℝ} {d : ℝ} (h : ∀ s, x s ≤ y s + d) (s : S) (a : Act) :
    M.q x s a ≤ M.q y s a + d := by
  obtain ⟨δ, hδ, he, -⟩ := M.exists_min y s a
  rw [← he]; exact (M.q_le hδ).trans (ex_le_add (M.P_dist s a δ hδ) h)

lemma q_mono {x y : S → ℝ} (h : x ≤ y) (s : S) (a : Act) : M.q x s a ≤ M.q y s a := by
  simpa using M.q_le_add (d := 0) (fun s => by simpa using h s) s a

lemma q_nonneg {x : S → ℝ} (hx : 0 ≤ x) (s : S) (a : Act) : 0 ≤ M.q x s a := by
  obtain ⟨δ, hδ, he, -⟩ := M.exists_min x s a
  rw [← he]; exact ex_nonneg (M.P_dist s a δ hδ) hx

variable [Fintype Act] [Nonempty Act]

/-- The robust Bellman operator `ℬ` (Def. 2.4). -/
def B (x : S → ℝ) (s : S) : ℝ := M.r s + univ.sup' univ_nonempty fun a => M.q x s a

lemma q_le_B (x : S → ℝ) (s : S) (a : Act) : M.r s + M.q x s a ≤ M.B x s :=
  add_le_add_right (le_sup' (fun a => M.q x s a) (mem_univ a)) _

lemma exists_B_eq (x : S → ℝ) (s : S) : ∃ a, M.B x s = M.r s + M.q x s a := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := Act)) fun a => M.q x s a
  exact ⟨a, by rw [B, ha]⟩

lemma B_le_add {x y : S → ℝ} {d : ℝ} (h : ∀ s, x s ≤ y s + d) (s : S) :
    M.B x s ≤ M.B y s + d := by
  obtain ⟨a, ha⟩ := M.exists_B_eq x s
  rw [ha]; linarith [M.q_le_add h s a, M.q_le_B y s a]

lemma B_mono : Monotone M.B := fun x y h s => by
  simpa using M.B_le_add (d := 0) (fun s => by simpa using h s) s

lemma B_nonneg {x : S → ℝ} (hx : 0 ≤ x) : 0 ≤ M.B x := fun s => by
  obtain ⟨a, ha⟩ := M.exists_B_eq x s
  rw [Pi.zero_apply, ha]; exact add_nonneg (M.r_nonneg s) (M.q_nonneg hx s a)

/-! ### Escapes and traps (Defs. 3.1, 3.2) -/

/-- Zero-reward states. -/
def Z : Set S := {s | M.r s = 0}

/-- `s` `λ`-escapes `T` (Def. 3.1). -/
def Escapes (x : S → ℝ) (lam : ℝ) (T : Set S) (s : S) : Prop :=
  ∃ a, lam ≤ M.q x s a ∧ ∀ δ ∈ M.P s a, ¬ supp δ ⊆ T

/-- `T` is a `λ`-trap for `x` (Def. 3.2). -/
def IsTrap (x : S → ℝ) (lam : ℝ) (T : Set S) : Prop :=
  T ⊆ M.Z ∧ ∀ s ∈ T, ¬ M.Escapes x lam T s

/-- `𝒯_x^λ`, the union of all `λ`-traps. -/
def trapSet (x : S → ℝ) (lam : ℝ) : Set S := ⋃₀ {T | M.IsTrap x lam T}

/-- The values `λ > 0` at which `s` is not trapped. -/
def W (x : S → ℝ) (s : S) : Set ℝ := {lam | 0 < lam ∧ s ∉ M.trapSet x lam}

/-- Our sound robust Bellman operator `𝒜` (Def. 3.5). -/
def Aop (x : S → ℝ) (s : S) : ℝ :=
  if M.r s = 0 then sSup (M.W x s ∪ {0}) else M.B x s

/-- `Q_x`: the finitely many continuation values at zero-reward states. -/
def Qset (x : S → ℝ) : Finset ℝ :=
  (univ.filter fun p : S × Act => M.r p.1 = 0).image fun p => M.q x p.1 p.2

lemma q_mem_Qset (x : S → ℝ) {s : S} (hs : s ∈ M.Z) (a : Act) : M.q x s a ∈ M.Qset x :=
  mem_image.2 ⟨(s, a), by simpa [Z] using hs, rfl⟩

/-- **Lemma 3.9.** -/
theorem isTrap_iff (x : S → ℝ) (lam : ℝ) (T : Set S) :
    M.IsTrap x lam T ↔
      T ⊆ M.Z ∧ ∀ s ∈ T, ∀ a, M.q x s a < lam ∨ ∃ δ ∈ M.P s a, supp δ ⊆ T := by
  unfold IsTrap Escapes
  refine and_congr Iff.rfl (forall₂_congr fun s _ => ?_)
  push Not
  refine forall_congr' fun a => ?_
  constructor
  · intro h; by_cases hl : lam ≤ M.q x s a
    · exact Or.inr (h hl)
    · exact Or.inl (not_le.1 hl)
  · rintro (h | h) hl
    · exact absurd hl (not_le.2 h)
    · exact h

lemma Escapes.anti {x : S → ℝ} {lam : ℝ} {T T' : Set S} {s : S} (hT : T ⊆ T')
    (h : M.Escapes x lam T' s) : M.Escapes x lam T s := by
  obtain ⟨a, ha, hn⟩ := h
  exact ⟨a, ha, fun δ hδ h' => hn δ hδ (h'.trans hT)⟩

/-- **Lemma 3.3.** `𝒯_x^λ` is the largest `λ`-trap. -/
theorem trapSet_isTrap (x : S → ℝ) (lam : ℝ) : M.IsTrap x lam (M.trapSet x lam) := by
  refine ⟨Set.sUnion_subset fun T hT => hT.1, fun s hs hesc => ?_⟩
  obtain ⟨T, hT, hsT⟩ := hs
  exact hT.2 s hsT (hesc.anti M (Set.subset_sUnion_of_mem hT))

theorem subset_trapSet {x : S → ℝ} {lam : ℝ} {T : Set S} (h : M.IsTrap x lam T) :
    T ⊆ M.trapSet x lam :=
  Set.subset_sUnion_of_mem h

lemma trapSet_subset_Z (x : S → ℝ) (lam : ℝ) : M.trapSet x lam ⊆ M.Z :=
  (M.trapSet_isTrap x lam).1

/-- A trap for `x` at level `λ` is a trap for `y` at level `λ + d` when `y ≤ x + d`. -/
lemma IsTrap.shift {x y : S → ℝ} {lam d : ℝ} {T : Set S} (h : ∀ s, y s ≤ x s + d)
    (hT : M.IsTrap x lam T) : M.IsTrap y (lam + d) T := by
  refine ⟨hT.1, fun s hs ⟨a, ha, hn⟩ => hT.2 s hs ⟨a, ?_, hn⟩⟩
  linarith [M.q_le_add h s a]

lemma IsTrap.mono_lam {x : S → ℝ} {lam lam' : ℝ} {T : Set S} (hl : lam ≤ lam')
    (hT : M.IsTrap x lam T) : M.IsTrap x lam' T :=
  ⟨hT.1, fun s hs ⟨a, ha, hn⟩ => hT.2 s hs ⟨a, hl.trans ha, hn⟩⟩

/-- **Lemma 3.10.** -/
theorem trapSet_mono {x : S → ℝ} {lam lam' : ℝ} (hl : lam ≤ lam') :
    M.trapSet x lam ⊆ M.trapSet x lam' :=
  M.subset_trapSet ((M.trapSet_isTrap x lam).mono_lam M hl)

lemma trapSet_anti_x {x y : S → ℝ} (hxy : x ≤ y) (lam : ℝ) :
    M.trapSet y lam ⊆ M.trapSet x lam := by
  have := (M.trapSet_isTrap y lam).shift M (x := y) (y := x) (d := 0)
    (fun s => by simpa using hxy s)
  simpa using M.subset_trapSet this

/-- Core of Lemma 3.6: non-trapped levels are dominated by non-trapped levels in `Q_x`. -/
lemma exists_Qset_of_not_mem {x : S → ℝ} {s : S} (hs : s ∈ M.Z) {lam : ℝ}
    (hnt : s ∉ M.trapSet x lam) :
    ∃ μ ∈ M.Qset x, lam ≤ μ ∧ s ∉ M.trapSet x μ := by
  set C := (M.Qset x).filter fun μ => lam ≤ μ
  by_cases hC : C.Nonempty
  · refine ⟨C.min' hC, (mem_filter.1 (C.min'_mem hC)).1, (mem_filter.1 (C.min'_mem hC)).2,
      fun hmem => hnt ?_⟩
    refine M.subset_trapSet ⟨(M.trapSet_isTrap x _).1, fun t ht ⟨a, ha, hn⟩ => ?_⟩ hmem
    refine (M.trapSet_isTrap x _).2 t ht ⟨a, ?_, hn⟩
    exact C.min'_le _ (mem_filter.2 ⟨M.q_mem_Qset x ((M.trapSet_subset_Z x _) ht) a, ha⟩)
  · refine absurd (M.subset_trapSet ⟨subset_rfl, fun t ht ⟨a, ha, _⟩ => hC ?_⟩ hs) hnt
    exact ⟨_, mem_filter.2 ⟨M.q_mem_Qset x ht a, ha⟩⟩

/-- The candidate maximum in Lemma 3.6. -/
def Amax (x : S → ℝ) (s : S) : ℝ :=
  (insert 0 ((M.Qset x).filter fun μ => s ∉ M.trapSet x μ)).max' (insert_nonempty _ _)

lemma isGreatest_Amax (x : S → ℝ) {s : S} (hs : s ∈ M.Z) :
    IsGreatest (M.W x s ∪ {0}) (M.Amax x s) := by
  set F := insert 0 ((M.Qset x).filter fun μ => s ∉ M.trapSet x μ)
  have h0 : (0 : ℝ) ≤ M.Amax x s := F.le_max' 0 (mem_insert_self _ _)
  refine ⟨?_, ?_⟩
  · have hm := F.max'_mem (insert_nonempty _ _)
    rcases mem_insert.1 hm with h | h
    · exact Or.inr h
    · rcases h0.lt_or_eq with hlt | heq
      · exact Or.inl ⟨hlt, (mem_filter.1 h).2⟩
      · exact Or.inr heq.symm
  · rintro l (⟨hl, hnt⟩ | hl)
    · obtain ⟨μ, hμ, hle, hμt⟩ := M.exists_Qset_of_not_mem hs hnt
      exact hle.trans (F.le_max' μ (mem_insert_of_mem (mem_filter.2 ⟨hμ, hμt⟩)))
    · rw [Set.mem_singleton_iff.1 hl]; exact h0

/-- **Lemma 3.6.** On zero-reward states, `𝒜(x)(s) = max({λ ∈ Q_x | s ∉ 𝒯_x^λ} ∪ {0})`. -/
theorem Aop_eq_max (x : S → ℝ) {s : S} (hs : s ∈ M.Z) :
    M.Aop x s =
      (insert 0 ((M.Qset x).filter fun μ => s ∉ M.trapSet x μ)).max' (insert_nonempty _ _) := by
  have hs' : M.r s = 0 := hs
  rw [Aop, ite_eq_left hs']
  exact (M.isGreatest_Amax x hs).csSup_eq

lemma Aop_of_Z {x : S → ℝ} {s : S} (hs : s ∈ M.Z) :
    M.Aop x s = sSup (M.W x s ∪ {0}) := ite_eq_left hs

lemma Aop_of_not_Z {x : S → ℝ} {s : S} (hs : s ∉ M.Z) : M.Aop x s = M.B x s := ite_eq_right hs

lemma Aop_nonneg_of_Z (x : S → ℝ) {s : S} (hs : s ∈ M.Z) : 0 ≤ M.Aop x s := by
  rw [M.Aop_eq_max x hs]; exact le_max' _ 0 (mem_insert_self _ _)

lemma le_Aop_of_W {x : S → ℝ} {s : S} (hs : s ∈ M.Z) {lam : ℝ} (hl : lam ∈ M.W x s) :
    lam ≤ M.Aop x s := by
  rw [M.Aop_eq_max x hs, ← Amax]; exact (M.isGreatest_Amax x hs).2 (Or.inl hl)

lemma Aop_attained (x : S → ℝ) {s : S} (hs : s ∈ M.Z) :
    M.Aop x s = 0 ∨ (0 < M.Aop x s ∧ s ∉ M.trapSet x (M.Aop x s)) := by
  have := (M.isGreatest_Amax x hs).1
  rw [Amax, ← M.Aop_eq_max x hs] at this
  rcases this with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma Aop_mem_Qset (x : S → ℝ) {s : S} (hs : s ∈ M.Z) :
    M.Aop x s = 0 ∨ M.Aop x s ∈ M.Qset x := by
  have hm := Finset.max'_mem _ (insert_nonempty 0 ((M.Qset x).filter fun μ => s ∉ M.trapSet x μ))
  rw [← M.Aop_eq_max x hs] at hm
  rcases mem_insert.1 hm with h | h
  · exact Or.inl h
  · exact Or.inr (mem_filter.1 h).1

lemma Aop_nonneg {x : S → ℝ} (hx : 0 ≤ x) : 0 ≤ M.Aop x := fun s => by
  by_cases hs : s ∈ M.Z
  · exact M.Aop_nonneg_of_Z x hs
  · rw [Aop_of_not_Z M hs]; exact M.B_nonneg hx s

/-- **Lemma 3.11.** A zero-reward state is trapped at `λ` iff `𝒜(x)(s) < λ`. -/
theorem mem_trapSet_iff {x : S → ℝ} {s : S} (hs : s ∈ M.Z) {lam : ℝ} (hl : 0 < lam) :
    s ∈ M.trapSet x lam ↔ M.Aop x s < lam := by
  constructor
  · intro h
    by_contra hle; push Not at hle
    rcases M.Aop_attained x hs with h0 | ⟨_, hnt⟩
    · linarith
    · exact hnt (M.trapSet_mono hle h)
  · intro h
    by_contra hnt
    exact absurd (M.le_Aop_of_W hs ⟨hl, hnt⟩) (not_le.2 h)

theorem trapSet_eq {x : S → ℝ} {lam : ℝ} (hl : 0 < lam) :
    M.trapSet x lam = {s | s ∈ M.Z ∧ M.Aop x s < lam} := by
  ext s
  constructor
  · intro h
    have hZ := M.trapSet_subset_Z x lam h
    exact ⟨hZ, (M.mem_trapSet_iff hZ hl).1 h⟩
  · rintro ⟨hs, h⟩; exact (M.mem_trapSet_iff hs hl).2 h

/-- **Lemma 3.12.** `𝒜` is monotone. -/
theorem Aop_mono : Monotone M.Aop := by
  intro x y hxy s
  by_cases hs : s ∈ M.Z
  · rcases M.Aop_attained x hs with h0 | ⟨hpos, hnt⟩
    · rw [h0]; exact M.Aop_nonneg_of_Z y hs
    · exact M.le_Aop_of_W hs ⟨hpos, fun h => hnt (M.trapSet_anti_x hxy _ h)⟩
  · rw [Aop_of_not_Z M hs, Aop_of_not_Z M hs]; exact M.B_mono hxy s

/-- **Lemma B.1 (1).** `𝒜(x) ≤ ℬ(x)`. -/
theorem Aop_le_B {x : S → ℝ} (hx : 0 ≤ x) : M.Aop x ≤ M.B x := by
  intro s
  by_cases hs : s ∈ M.Z
  · by_contra hlt; push Not at hlt
    have hB := M.B_nonneg hx s
    rcases M.Aop_attained x hs with h0 | ⟨hpos, hnt⟩
    · simp only [Pi.zero_apply] at hB; linarith
    · refine hnt (M.subset_trapSet ⟨Set.singleton_subset_iff.2 hs, ?_⟩ rfl)
      rintro t rfl ⟨a, ha, -⟩
      have := M.q_le_B x t a
      have hr : M.r t = 0 := hs
      linarith
  · rw [Aop_of_not_Z M hs]

/-- **Lemma B.1 (2).** If `x ≤ 𝒜(x)` then `𝒜(x) = ℬ(x)`. -/
theorem Aop_eq_B {x : S → ℝ} (hx : 0 ≤ x) (hxA : x ≤ M.Aop x) : M.Aop x = M.B x := by
  funext s
  refine le_antisymm (M.Aop_le_B hx s) ?_
  by_contra hlt; push Not at hlt
  have hs : s ∈ M.Z := by
    by_contra hs; rw [Aop_of_not_Z M hs] at hlt; exact lt_irrefl _ hlt
  have hr : M.r s = 0 := hs
  obtain ⟨a, ha⟩ := M.exists_B_eq x s
  set l := M.B x s
  have hA0 := M.Aop_nonneg_of_Z x hs
  have hl : 0 < l := by linarith
  have htr : s ∈ M.trapSet x l := (M.mem_trapSet_iff hs hl).2 hlt
  rcases (M.isTrap_iff x l _).1 (M.trapSet_isTrap x l) |>.2 s htr a with h | ⟨δ, hδ, hsupp⟩
  · linarith
  · have : ex δ x < l := ex_lt_of_supp (M.P_dist s a δ hδ) fun t ht => by
      have ht' := hsupp ht
      have := (M.mem_trapSet_iff (M.trapSet_subset_Z x l ht') hl).1 ht'
      exact (hxA t).trans_lt this
    have := M.q_le (x := x) hδ
    linarith

lemma iterate_mono_le {f : (S → ℝ) → S → ℝ} (hf : Monotone f) (h0 : 0 ≤ f 0) :
    Monotone fun n => f^[n] 0 :=
  hf.monotone_iterate_of_le_map h0

/-- **Lemma B.1 (3).** `𝒜ⁿ(0) = ℬⁿ(0)`. -/
theorem Aop_iterate_eq (n : ℕ) : M.Aop^[n] 0 = M.B^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmono := iterate_mono_le M.Aop_mono (M.Aop_nonneg le_rfl)
    have hnn : 0 ≤ M.Aop^[n] 0 := hmono (Nat.zero_le n)
    have hle : M.Aop^[n] 0 ≤ M.Aop (M.Aop^[n] 0) := by
      have : M.Aop^[n] 0 ≤ M.Aop^[n + 1] 0 := hmono (Nat.le_succ n)
      rwa [Function.iterate_succ_apply'] at this
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', M.Aop_eq_B hnn hle, ih]

/-! ### The value `V` -/

/-- The value is finite: the Bellman iterates from `0` are bounded. -/
def FiniteValue : Prop := ∀ s, BddAbove (Set.range fun n => (M.B^[n] 0) s)

/-- The value `V = sup_n ℬⁿ(0)` (the paper notes this is well known, proof of Lem. 3.13). -/
def V (s : S) : ℝ := ⨆ n, (M.B^[n] 0) s

lemma B_iterate_mono : Monotone fun n => M.B^[n] (0 : S → ℝ) :=
  iterate_mono_le M.B_mono (M.B_nonneg le_rfl)

variable {M}

lemma le_V (hV : M.FiniteValue) (n : ℕ) : M.B^[n] 0 ≤ M.V := fun s => le_ciSup (hV s) n

lemma V_nonneg (hV : M.FiniteValue) : 0 ≤ M.V := le_V hV 0

lemma exists_close (hV : M.FiniteValue) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ s, M.V s ≤ (M.B^[n] 0) s + ε := by
  have h : ∀ s, ∀ᶠ n in Filter.atTop, M.V s < (M.B^[n] 0) s + ε := fun s => by
    have ht := tendsto_atTop_ciSup (fun m n h => M.B_iterate_mono h s) (hV s)
    have := (tendsto_order.1 ht).1 (M.V s - ε) (by show M.V s - ε < M.V s; linarith)
    exact this.mono fun n hn => by simp only [V] at *; linarith
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 h).exists
  exact ⟨n, fun s => (hn s).le⟩

lemma B_V (hV : M.FiniteValue) : M.B M.V = M.V := by
  funext s
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_close hV hε
    have := M.B_le_add hn s
    rw [← Function.iterate_succ_apply' M.B n] at this
    linarith [le_V hV (n + 1) s]
  · refine ciSup_le fun n => ?_
    cases n with
    | zero => exact M.B_nonneg (V_nonneg hV) s
    | succ n =>
      rw [Function.iterate_succ_apply']; exact M.B_mono (le_V hV n) s

/-- **Lemma 3.13.** `V` is the least fixed point of `𝒜` (among nonnegative vectors). -/
theorem Aop_V (hV : M.FiniteValue) : M.Aop M.V = M.V := by
  have hle : M.V ≤ M.Aop M.V := fun s => ciSup_le fun n => by
    rw [← M.Aop_iterate_eq]
    have hmono := iterate_mono_le M.Aop_mono (M.Aop_nonneg le_rfl)
    refine ((hmono (Nat.le_succ n) : M.Aop^[n] 0 ≤ M.Aop^[n + 1] 0) s).trans ?_
    show (M.Aop^[n + 1] 0) s ≤ _
    rw [Function.iterate_succ_apply']
    exact M.Aop_mono (by rw [M.Aop_iterate_eq]; exact le_V hV n) s
  rw [M.Aop_eq_B (V_nonneg hV) hle, B_V hV]

theorem V_le_of_fixed {u : S → ℝ} (hu : 0 ≤ u) (hfix : M.Aop u = u) :
    M.V ≤ u := by
  have : ∀ n, M.Aop^[n] 0 ≤ u := fun n => by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply', ← hfix]; exact M.Aop_mono ih
  intro s
  exact ciSup_le fun n => by rw [← M.Aop_iterate_eq]; exact this n s

/-- Key step of Theorem 3.14: if `x - V ≤ γ` with equality at `s`, and action `α` makes the
Bellman inequality at `s` tight for `x`, then nature's `V`-optimal response at `(s, α)` stays in
the states of maximal gap `γ` and has `x`-expectation `x(s) - r(s)`. -/
lemma exists_maxgap_witness (hV : M.FiniteValue) {x : S → ℝ} {γ : ℝ}
    (hγ : ∀ t, x t - M.V t ≤ γ) {s : S} (hsγ : x s - M.V s = γ) {a : Act}
    (ha : x s - M.r s ≤ M.q x s a) :
    ∃ δ ∈ M.P s a, (∀ t ∈ supp δ, x t - M.V t = γ) ∧ ex δ x = x s - M.r s := by
  obtain ⟨δ, hδ, he, -⟩ := M.exists_min M.V s a
  have hd := M.P_dist s a δ hδ
  have h1 := M.q_le (x := x) hδ
  have h2 : ex δ x ≤ ex δ M.V + γ := ex_le_add hd fun t => by linarith [hγ t]
  have h3 := M.q_le_B M.V s a
  rw [B_V hV] at h3
  have hsub : ex δ (fun t => x t - M.V t) = ex δ x - ex δ M.V := by
    simp [ex, mul_sub, sum_sub_distrib]
  refine ⟨δ, hδ, fun t ht => ?_, by linarith⟩
  exact eq_on_supp_of_le hd (f := fun t => x t - M.V t) (c := γ) (fun t _ => hγ t)
    (by linarith) t ht

/-- **Theorem 3.14.** Every post-fixed point of `𝒜` lies below `V`. -/
theorem le_V_of_le_Aop (hV : M.FiniteValue) {x : S → ℝ} (hx : 0 ≤ x) (hxA : x ≤ M.Aop x) :
    x ≤ M.V := by
  by_contra hcon
  obtain ⟨s1, hs1⟩ : ∃ s, M.V s < x s := by
    by_contra h; push Not at h; exact hcon h
  have : Nonempty S := ⟨s1⟩
  have hAB := M.Aop_eq_B hx hxA
  have hBV := B_V hV
  set γ := univ.sup' univ_nonempty fun s => x s - M.V s with hγdef
  have hγ : ∀ s, x s - M.V s ≤ γ := fun s => le_sup' (fun s => x s - M.V s) (mem_univ s)
  have hγpos : 0 < γ := by linarith [hγ s1]
  set Mset : Finset S := univ.filter fun s => x s - M.V s = γ
  have hMne : Mset.Nonempty := by
    obtain ⟨s, -, hs⟩ := exists_mem_eq_sup' (univ_nonempty (α := S)) fun s => x s - M.V s
    exact ⟨s, mem_filter.2 ⟨mem_univ _, hs.symm⟩⟩
  set lam := Mset.inf' hMne x
  set T : Set S := {s | s ∈ Mset ∧ x s = lam}
  have hlamM : ∀ s ∈ Mset, lam ≤ x s := fun s hs => inf'_le x hs
  obtain ⟨s0, hs0M, hs0⟩ := exists_mem_eq_inf' hMne x
  have hlampos : 0 < lam := by
    have := (mem_filter.1 hs0M).2
    show 0 < Mset.inf' hMne x
    have h0 : 0 ≤ M.V s0 := V_nonneg hV s0
    rw [hs0]; linarith
  have G : ∀ s ∈ Mset, ∀ a, x s - M.r s ≤ M.q x s a →
      ∃ δ ∈ M.P s a, (supp δ ⊆ {t | t ∈ Mset}) ∧ ex δ x = x s - M.r s := by
    intro s hs a ha
    obtain ⟨δ, hδ, hsupp, he⟩ := exists_maxgap_witness hV hγ (mem_filter.1 hs).2 ha
    exact ⟨δ, hδ, fun t ht => mem_filter.2 ⟨mem_univ _, hsupp t ht⟩, he⟩
  have hsupp_ge : ∀ δ : S → ℝ, supp δ ⊆ {t | t ∈ Mset} → ∀ t ∈ supp δ, lam ≤ x t :=
    fun δ h t ht => hlamM t (h ht)
  -- (I) T ⊆ Z
  have hTZ : T ⊆ M.Z := by
    rintro s ⟨hsM, hsl⟩
    obtain ⟨a, ha⟩ := M.exists_B_eq x s
    have hxs : x s ≤ M.B x s := by rw [← hAB]; exact hxA s
    obtain ⟨δ, hδ, hsupp, he⟩ := G s hsM a (by linarith)
    have := le_ex_of_supp (M.P_dist s a δ hδ) (hsupp_ge δ hsupp)
    have := M.r_nonneg s
    show M.r s = 0
    linarith
  -- (II) T is a λ-trap
  have hTtrap : M.IsTrap x lam T := by
    refine (M.isTrap_iff x lam T).2 ⟨hTZ, fun s hsT a => ?_⟩
    by_cases hq : M.q x s a < lam
    · exact Or.inl hq
    · push Not at hq
      have hr : M.r s = 0 := hTZ hsT
      obtain ⟨hsM, hsl⟩ := hsT
      obtain ⟨δ, hδ, hsupp, he⟩ := G s hsM a (by rw [hr, hsl]; linarith)
      refine Or.inr ⟨δ, hδ, fun t ht => ⟨hsupp ht, ?_⟩⟩
      rw [hr, hsl, sub_zero] at he
      exact eq_on_supp_of_ge (M.P_dist s a δ hδ) (f := x) (c := lam)
        (hsupp_ge δ hsupp) he.le t ht
  -- (III) contradiction
  have hs0T : s0 ∈ T := ⟨hs0M, hs0.symm⟩
  have := (M.mem_trapSet_iff (hTZ hs0T) hlampos).1 (M.subset_trapSet hTtrap hs0T)
  linarith [hxA s0]

/-- **Theorem 3.8 (Soundness).** `𝒜` is monotone and `V` is its unique (nonnegative) fixed
point. -/
theorem soundness (hV : M.FiniteValue) :
    Monotone M.Aop ∧ M.Aop M.V = M.V ∧ ∀ x, 0 ≤ x → M.Aop x = x → x = M.V :=
  ⟨M.Aop_mono, Aop_V hV, fun _ hx hfix =>
    le_antisymm (le_V_of_le_Aop hV hx hfix.symm.le) (V_le_of_fixed hx hfix)⟩

end RMDP

end RobustVI
