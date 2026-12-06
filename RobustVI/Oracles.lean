import RobustVI.Basic

/-!
# Optimized escape oracles (Section 4.4, Appendix E)

For distance-based uncertainty sets `𝒫 = {δ ∈ Δ(S) | supp δ ⊆ S₀, d(δ, μ) ≤ ρ}` we characterize
when nature can choose `δ ∈ 𝒫` with `supp δ ⊆ T`:

* Lemma 4.5 (`lp_escape`): `L_p`-norm balls, `1 ≤ p < ∞`.
* Lemma E.1 (`chi2_escape`): Pearson `χ²` balls.
* Lemma E.2 (`kl_escape`): forward KL balls.

Throughout, `A = S₀ ∩ T` and `B = S₀ \ T`.
-/

open Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace RobustVI

variable {S : Type*} [Fintype S] [DecidableEq S]

section common

variable {μ δ : S → ℝ} {S0 T : Finset S}

lemma sum_A_of_supp (hδ : IsDist δ) (hs : supp δ ⊆ ↑S0) (ht : supp δ ⊆ ↑T) :
    ∑ s ∈ S0 ∩ T, δ s = 1 := by
  rw [← hδ.2]
  refine sum_subset (subset_univ _) fun s _ hA => ?_
  by_contra h
  exact hA (mem_inter.2 ⟨hs h, ht h⟩)

lemma nonempty_A (hδ : IsDist δ) (hs : supp δ ⊆ ↑S0) (ht : supp δ ⊆ ↑T) :
    (S0 ∩ T).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have := sum_A_of_supp hδ hs ht
  rw [h, sum_empty] at this; exact zero_ne_one this

lemma sum_A_add_B (hμ : IsDist μ) (hμS : ∀ s ∉ S0, μ s = 0) :
    ∑ s ∈ S0 ∩ T, μ s + ∑ s ∈ S0 \ T, μ s = 1 := by
  rw [sum_inter_add_sum_sdiff, ← hμ.2]
  exact sum_subset (subset_univ _) fun s _ h => hμS s h

lemma delta_zero_of_not_A (hs : supp δ ⊆ ↑S0) (ht : supp δ ⊆ ↑T) {s : S}
    (h : s ∉ S0 ∩ T) : δ s = 0 := by
  by_contra h'; exact h (mem_inter.2 ⟨hs h', ht h'⟩)

lemma supp_ite_A {f : S → ℝ} :
    supp (fun s => if s ∈ S0 ∩ T then f s else 0) ⊆ ↑S0 ∩ ↑T := by
  intro s hs
  by_contra h
  exact hs (ite_eq_right (by simpa using h))

end common

/-! ### `L_p`-norm balls -/

/-- The `L_p` distance `‖δ - μ‖_p`. -/
def lpDist (p : ℝ) (δ μ : S → ℝ) : ℝ := (∑ s, |δ s - μ s| ^ p) ^ (1 / p)

/-- **Lemma 4.5.** Escape oracle for `L_p`-norm balls (`1 ≤ p < ∞`). -/
theorem lp_escape {p ρ : ℝ} (hp : 1 ≤ p) {μ : S → ℝ} (hμ : IsDist μ) {S0 T : Finset S}
    (hμS : ∀ s ∉ S0, μ s = 0) :
    (∃ δ, IsDist δ ∧ supp δ ⊆ ↑S0 ∧ lpDist p δ μ ≤ ρ ∧ supp δ ⊆ ↑T) ↔
      (S0 ∩ T).Nonempty ∧
        (∑ s ∈ S0 \ T, μ s ^ p + (∑ s ∈ S0 \ T, μ s) ^ p / ((S0 ∩ T).card : ℝ) ^ (p - 1))
          ^ (1 / p) ≤ ρ := by
  set A := S0 ∩ T
  set Bs := S0 \ T
  set m := ∑ s ∈ Bs, μ s
  set n : ℝ := (A.card : ℝ)
  have hp0 : p ≠ 0 := by linarith
  have hm0 : 0 ≤ m := sum_nonneg fun s _ => hμ.1 s
  have hAB : ∑ s ∈ A, μ s + m = 1 := sum_A_add_B (T := T) hμ hμS
  -- splitting the sum
  have hsplit : ∀ δ : S → ℝ, (∀ s, s ∉ A → δ s = 0) →
      ∑ s, |δ s - μ s| ^ p = ∑ s ∈ Bs, μ s ^ p + ∑ s ∈ A, |δ s - μ s| ^ p := by
    intro δ hδ
    rw [← sum_subset (subset_univ S0) fun s _ hs => by
      rw [hδ s (fun h => hs (mem_inter.1 h).1), hμS s hs, sub_zero, abs_zero, zero_rpow hp0],
      ← sum_inter_add_sum_sdiff S0 T, add_comm]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [hδ s (fun h => (mem_sdiff.1 hs).2 (mem_inter.1 h).2), zero_sub, abs_neg,
      abs_of_nonneg (hμ.1 s)]
  -- key identity
  have hid : 0 < n → n * (m / n) ^ p = m ^ p / n ^ (p - 1) := fun hn => by
    rw [div_rpow hm0 hn.le, rpow_sub_one hn.ne']
    have := rpow_pos_of_pos hn p
    field_simp
  -- lower bound via Jensen
  have hlow : ∀ δ : S → ℝ, IsDist δ → supp δ ⊆ ↑S0 → supp δ ⊆ ↑T → 0 < n →
      m ^ p / n ^ (p - 1) ≤ ∑ s ∈ A, |δ s - μ s| ^ p := by
    intro δ hδ hs ht hn
    have hdA := sum_A_of_supp hδ hs ht
    have hmeq : m = ∑ s ∈ A, (δ s - μ s) := by rw [sum_sub_distrib, hdA]; linarith
    have hJ := rpow_arith_mean_le_arith_mean_rpow A (fun _ => 1 / n) (fun s => |δ s - μ s|)
      (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp; rfl)
      (fun _ _ => abs_nonneg _) hp
    rw [← mul_sum, ← mul_sum] at hJ
    have h1 : m / n ≤ 1 / n * ∑ s ∈ A, |δ s - μ s| := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hmeq ▸ sum_le_sum fun s _ => le_abs_self _) hn.le
    have h2 := rpow_le_rpow (div_nonneg hm0 hn.le) h1 (by linarith : 0 ≤ p)
    rw [← hid hn]
    have h3 := (h2.trans hJ)
    calc n * (m / n) ^ p ≤ n * (1 / n * ∑ s ∈ A, |δ s - μ s| ^ p) :=
          mul_le_mul_of_nonneg_left h3 hn.le
      _ = _ := by field_simp
  constructor
  · rintro ⟨δ, hδ, hs, hρ, ht⟩
    have hA := nonempty_A hδ hs ht
    have hn : 0 < n := by simp only [n]; exact_mod_cast hA.card_pos
    refine ⟨hA, le_trans ?_ hρ⟩
    unfold lpDist
    refine rpow_le_rpow (add_nonneg (sum_nonneg fun s _ => rpow_nonneg (hμ.1 s) p)
      (div_nonneg (rpow_nonneg hm0 p) (rpow_nonneg hn.le _))) ?_ (by positivity)
    rw [hsplit δ fun s h => delta_zero_of_not_A hs ht h]
    linarith [hlow δ hδ hs ht hn]
  · rintro ⟨hA, hρ⟩
    have hn : 0 < n := by simp only [n]; exact_mod_cast hA.card_pos
    set δ : S → ℝ := fun s => if s ∈ A then μ s + m / n else 0
    have hsupp := supp_ite_A (S0 := S0) (T := T) (f := fun s => μ s + m / n)
    refine ⟨δ, ⟨fun s => ?_, ?_⟩, fun s h => (hsupp h).1, ?_, fun s h => (hsupp h).2⟩
    · simp only [δ]; split_ifs
      · exact add_nonneg (hμ.1 s) (div_nonneg hm0 hn.le)
      · exact le_rfl
    · simp only [δ]
      rw [sum_ite_mem, univ_inter, sum_add_distrib, sum_const, nsmul_eq_mul]
      show ∑ x ∈ A, μ x + n * (m / n) = 1
      rw [mul_div_cancel₀ _ hn.ne']; exact hAB
    · unfold lpDist
      rw [hsplit δ fun s h => ite_eq_right h]
      have : ∑ s ∈ A, |δ s - μ s| ^ p = n * (m / n) ^ p := by
        rw [sum_congr rfl fun s hs => by
          simp only [δ]
          rw [ite_eq_left hs, add_sub_cancel_left, abs_of_nonneg (div_nonneg hm0 hn.le)],
          sum_const, nsmul_eq_mul]
      rw [this, hid hn]; exact hρ

/-! ### Pearson `χ²` balls -/

/-- Pearson `χ²` divergence over the base support `S₀`. -/
def chi2 (S0 : Finset S) (δ μ : S → ℝ) : ℝ := ∑ s ∈ S0, (δ s - μ s) ^ 2 / μ s

/-- **Lemma E.1.** Escape oracle for Pearson `χ²` balls, `supp μ = S₀`. -/
theorem chi2_escape {ρ : ℝ} {μ : S → ℝ} (hμ : IsDist μ) {S0 T : Finset S}
    (hμpos : ∀ s ∈ S0, 0 < μ s) (hμS : ∀ s ∉ S0, μ s = 0) :
    (∃ δ, IsDist δ ∧ supp δ ⊆ ↑S0 ∧ chi2 S0 δ μ ≤ ρ ∧ supp δ ⊆ ↑T) ↔
      (S0 ∩ T).Nonempty ∧ (∑ s ∈ S0 \ T, μ s) / (∑ s ∈ S0 ∩ T, μ s) ≤ ρ := by
  set A := S0 ∩ T
  set Bs := S0 \ T
  set m := ∑ s ∈ Bs, μ s
  set a := ∑ s ∈ A, μ s
  have hAB : a + m = 1 := sum_A_add_B hμ hμS
  have hsplit : ∀ δ : S → ℝ, (∀ s, s ∉ A → δ s = 0) →
      chi2 S0 δ μ = m + ∑ s ∈ A, (δ s - μ s) ^ 2 / μ s := by
    intro δ hδ
    rw [chi2, ← sum_inter_add_sum_sdiff S0 T, add_comm]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_sdiff.1 hs
    rw [hδ s (fun h => hs'.2 (mem_inter.1 h).2)]
    have := hμpos s hs'.1
    rw [zero_sub, neg_sq]; field_simp
  have hapos : A.Nonempty → 0 < a := fun hA =>
    sum_pos (fun s hs => hμpos s (mem_inter.1 hs).1) hA
  have hval : 0 < a → m + m ^ 2 / a = m / a := fun ha => by
    field_simp; nlinarith
  constructor
  · rintro ⟨δ, hδ, hs, hρ, ht⟩
    have hA := nonempty_A hδ hs ht
    have ha := hapos hA
    refine ⟨hA, le_trans ?_ hρ⟩
    rw [hsplit δ fun s h => delta_zero_of_not_A hs ht h, ← hval ha]
    have hmeq : m = ∑ s ∈ A, (δ s - μ s) := by
      rw [sum_sub_distrib, sum_A_of_supp hδ hs ht]; linarith
    have := sq_sum_div_le_sum_sq_div A (fun s => δ s - μ s)
      (fun s hs => hμpos s (mem_inter.1 hs).1)
    rw [← hmeq] at this
    linarith
  · rintro ⟨hA, hρ⟩
    have ha := hapos hA
    set δ : S → ℝ := fun s => if s ∈ A then μ s / a else 0
    have hsupp := supp_ite_A (S0 := S0) (T := T) (f := fun s => μ s / a)
    refine ⟨δ, ⟨fun s => ?_, ?_⟩, fun s h => (hsupp h).1, ?_, fun s h => (hsupp h).2⟩
    · simp only [δ]; split_ifs
      · exact div_nonneg (hμ.1 s) ha.le
      · exact le_rfl
    · simp only [δ]
      rw [sum_ite_mem, univ_inter, ← sum_div]; exact div_self ha.ne'
    · rw [hsplit δ fun s h => ite_eq_right h]
      refine le_trans (le_of_eq ?_) hρ
      rw [← hval ha]
      have hm : m = 1 - a := by linarith
      have hsum : ∑ s ∈ A, (δ s - μ s) ^ 2 / μ s = ∑ s ∈ A, m ^ 2 / a ^ 2 * μ s :=
        sum_congr rfl fun s hs => by
          simp only [δ]; rw [ite_eq_left hs]
          have := hμpos s (mem_inter.1 hs).1
          rw [hm]; field_simp
      rw [hsum, ← mul_sum]
      field_simp
      ring

/-! ### Forward KL balls -/

/-- Forward KL divergence over the base support `S₀` (with `0 log 0 = 0`, as `Real.log 0 = 0`). -/
def kl (S0 : Finset S) (δ μ : S → ℝ) : ℝ := ∑ s ∈ S0, δ s * Real.log (δ s / μ s)

/-- **Lemma E.2.** Escape oracle for forward KL balls, `supp μ = S₀`. -/
theorem kl_escape {ρ : ℝ} {μ : S → ℝ} (hμ : IsDist μ) {S0 T : Finset S}
    (hμpos : ∀ s ∈ S0, 0 < μ s) :
    (∃ δ, IsDist δ ∧ supp δ ⊆ ↑S0 ∧ kl S0 δ μ ≤ ρ ∧ supp δ ⊆ ↑T) ↔
      (S0 ∩ T).Nonempty ∧ -Real.log (∑ s ∈ S0 ∩ T, μ s) ≤ ρ := by
  set A := S0 ∩ T
  set a := ∑ s ∈ A, μ s
  have hsplit : ∀ δ : S → ℝ, (∀ s, s ∉ A → δ s = 0) →
      kl S0 δ μ = ∑ s ∈ A, δ s * Real.log (δ s / μ s) := by
    intro δ hδ
    rw [kl, ← sum_inter_add_sum_sdiff S0 T]
    rw [sum_eq_zero (s := S0 \ T) fun s hs => by
      rw [hδ s (fun h => (mem_sdiff.1 hs).2 (mem_inter.1 h).2), zero_mul], add_zero]
  have hapos : A.Nonempty → 0 < a := fun hA =>
    sum_pos (fun s hs => hμpos s (mem_inter.1 hs).1) hA
  constructor
  · rintro ⟨δ, hδ, hs, hρ, ht⟩
    have hA := nonempty_A hδ hs ht
    have ha := hapos hA
    refine ⟨hA, le_trans ?_ hρ⟩
    rw [hsplit δ fun s h => delta_zero_of_not_A hs ht h]
    have hdA := sum_A_of_supp hδ hs ht
    -- termwise Gibbs bound
    have hterm : ∀ s ∈ A,
        δ s - μ s / a ≤ δ s * Real.log (δ s / μ s) + δ s * Real.log a := by
      intro s hsA
      have hμs := hμpos s (mem_inter.1 hsA).1
      rcases (hδ.1 s).lt_or_eq with hpos | hzero
      · have hy : 0 < δ s * a / μ s := by positivity
        have hlog := one_sub_inv_le_log_of_pos hy
        rw [← mul_add, ← Real.log_mul (by positivity) ha.ne', div_mul_eq_mul_div]
        have : δ s * (1 - (δ s * a / μ s)⁻¹) = δ s - μ s / a := by
          field_simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left hlog hpos.le
      · rw [← hzero]; simp only [zero_sub, zero_mul, add_zero, zero_div, Real.log_zero]
        exact neg_nonpos.2 (div_nonneg hμs.le ha.le)
    have := sum_le_sum hterm
    rw [sum_sub_distrib, sum_add_distrib, ← sum_div, hdA, div_self ha.ne', ← sum_mul, hdA,
      one_mul] at this
    linarith
  · rintro ⟨hA, hρ⟩
    have ha := hapos hA
    set δ : S → ℝ := fun s => if s ∈ A then μ s / a else 0
    have hsupp := supp_ite_A (S0 := S0) (T := T) (f := fun s => μ s / a)
    refine ⟨δ, ⟨fun s => ?_, ?_⟩, fun s h => (hsupp h).1, ?_, fun s h => (hsupp h).2⟩
    · simp only [δ]; split_ifs
      · exact div_nonneg (hμ.1 s) ha.le
      · exact le_rfl
    · simp only [δ]
      rw [sum_ite_mem, univ_inter, ← sum_div]; exact div_self ha.ne'
    · rw [hsplit δ fun s h => ite_eq_right h]
      refine le_trans (le_of_eq ?_) hρ
      have hsum : ∑ s ∈ A, δ s * Real.log (δ s / μ s) = ∑ s ∈ A, μ s / a * -Real.log a :=
        sum_congr rfl fun s hs => by
          simp only [δ]; rw [ite_eq_left hs]
          have := hμpos s (mem_inter.1 hs).1
          have h1 : μ s / a / μ s = a⁻¹ := by field_simp
          rw [h1, Real.log_inv]
      rw [hsum, ← sum_mul, ← sum_div, div_self ha.ne', one_mul]

end RobustVI
