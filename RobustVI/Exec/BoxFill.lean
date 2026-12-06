import RobustVI.Basic

/-!
# Box filling

`boxFill l u m y` distributes mass `m` over states with bounds `l ≤ e ≤ u`, preferring states with
small `y`. It finds a threshold `θ` (a value of `y`): states with `y < θ` are filled to `u`,
states with `y > θ` stay at `l`, and states with `y = θ` share the rest proportionally. No sorting
is needed.

`box_opt` shows that any such threshold solution minimizes `∑ e y` over the box.
-/

open Finset

namespace RobustVI

namespace Exec

variable {n : ℕ}

/-- Mass when filling every state with `y ≤ t` to `u` and leaving the rest at `l`. -/
def massLE (l u y : Fin n → ℚ) (t : ℚ) : ℚ := ∑ s, if y s ≤ t then u s else l s

/-- The threshold: the least value `t` of `y` with `massLE t ≥ m`. -/
def theta (l u : Fin n → ℚ) (m : ℚ) (y : Fin n → ℚ) : ℚ :=
  if h : ((univ.image y).filter fun t => m ≤ massLE l u y t).Nonempty then
    ((univ.image y).filter fun t => m ≤ massLE l u y t).min' h
  else 0

/-- Greedy box filling. -/
def boxFill (l u : Fin n → ℚ) (m : ℚ) (y : Fin n → ℚ) : Fin n → ℚ :=
  let θ := theta l u m y
  let R := m - ∑ s, (if y s < θ then u s else l s)
  let W := ∑ s, (if y s = θ then u s - l s else 0)
  fun s =>
    if y s < θ then u s
    else if θ < y s then l s
    else if W = 0 then l s else l s + (u s - l s) * R / W

theorem boxFill_spec (l u : Fin n → ℚ) (m : ℚ) (y : Fin n → ℚ) (hn : 0 < n)
    (hlu : ∀ s, l s ≤ u s) (hl : ∑ s, l s ≤ m) (hu : m ≤ ∑ s, u s) :
    (∀ s, l s ≤ boxFill l u m y s ∧ boxFill l u m y s ≤ u s) ∧
      ∑ s, boxFill l u m y s = m ∧
      (∃ s0, y s0 = theta l u m y) ∧
      (∀ s, y s < theta l u m y → boxFill l u m y s = u s) ∧
      (∀ s, theta l u m y < y s → boxFill l u m y s = l s) := by
  set C := (univ.image y).filter fun t => m ≤ massLE l u y t
  have hne : (univ.image y).Nonempty := ⟨y ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hC : C.Nonempty := by
    refine ⟨(univ.image y).max' hne, mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    rw [massLE, sum_congr rfl fun s _ => if_pos ((univ.image y).le_max' _
      (mem_image_of_mem _ (mem_univ s)))]
    exact hu
  set θ := theta l u m y with hθ
  have hθC : θ = C.min' hC := by rw [hθ, theta, dif_pos hC]
  have hθmem : θ ∈ C := hθC ▸ min'_mem C hC
  obtain ⟨s0, -, hs0⟩ := mem_image.1 (mem_filter.1 hθmem).1
  set A := ∑ s, (if y s < θ then u s else l s)
  set R := m - A
  set W := ∑ s, (if y s = θ then u s - l s else 0)
  have hW0 : 0 ≤ W := sum_nonneg fun s _ => by split_ifs <;> linarith [hlu s]
  -- `R ≤ W`
  have hRW : R ≤ W := by
    have h1 : A + W = massLE l u y θ := by
      rw [massLE, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rcases lt_trichotomy (y s) θ with h | h | h
      · simp [h, h.le, ne_of_lt h]
      · simp [h]
      · have h1 : ¬ y s < θ := not_lt.2 h.le
        have h2 : ¬ y s ≤ θ := not_le.2 h
        simp [h1, h2, ne_of_gt h]
    have := (mem_filter.1 hθmem).2
    simp only [R]; linarith
  -- `0 ≤ R`
  have hR0 : 0 ≤ R := by
    set B := (univ.image y).filter fun t => t < θ
    by_cases hB : B.Nonempty
    · set t' := B.max' hB
      have ht'B := mem_filter.1 (max'_mem B hB)
      have ht'C : t' ∉ C := fun h => absurd (hθC ▸ C.min'_le t' h) (not_le.2 ht'B.2)
      have hlt : massLE l u y t' < m := by
        by_contra h; exact ht'C (mem_filter.2 ⟨ht'B.1, not_lt.1 h⟩)
      have heq : massLE l u y t' = A := by
        refine sum_congr rfl fun s _ => ?_
        have : y s ≤ t' ↔ y s < θ := ⟨fun h => h.trans_lt ht'B.2,
          fun h => B.le_max' _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ s), h⟩)⟩
        simp only [this]
      simp only [R]; linarith
    · have : A = ∑ s, l s := sum_congr rfl fun s _ => by
        rw [if_neg]; intro h
        exact hB ⟨y s, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ s), h⟩⟩
      simp only [R]; linarith
  have hval : ∀ s, boxFill l u m y s =
      (if y s < θ then u s else l s) +
        (if y s = θ ∧ W ≠ 0 then (u s - l s) * R / W else 0) := by
    intro s
    show (if y s < θ then u s else if θ < y s then l s else
      if W = 0 then l s else l s + (u s - l s) * R / W) = _
    rcases lt_trichotomy (y s) θ with h | h | h
    · simp [h, ne_of_lt h]
    · by_cases hW : W = 0 <;> simp [h, hW]
    · have h1 : ¬ y s < θ := not_lt.2 h.le
      simp [h, h1, ne_of_gt h]
  refine ⟨fun s => ?_, ?_, ⟨s0, hs0⟩, fun s h => ?_, fun s h => ?_⟩
  · rw [hval s]
    rcases lt_trichotomy (y s) θ with h | h | h
    · simp [h, ne_of_lt h, hlu s]
    · by_cases hW : W = 0
      · simp [h, hW, hlu s]
      · have hWp : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hW)
        have hq0 : 0 ≤ R / W := div_nonneg hR0 hW0
        have hq1 : R / W ≤ 1 := (div_le_one hWp).2 hRW
        have hd : 0 ≤ u s - l s := sub_nonneg.2 (hlu s)
        simp only [h, lt_irrefl, if_false, true_and, hW, not_false_eq_true, if_true]
        rw [mul_div_assoc, if_pos hW]
        constructor
        · nlinarith [mul_nonneg hd hq0]
        · nlinarith [mul_le_mul_of_nonneg_left hq1 hd]
    · have h1 : ¬ y s < θ := not_lt.2 h.le
      simp [h1, ne_of_gt h, hlu s]
  · rw [sum_congr rfl fun s _ => hval s, sum_add_distrib]
    by_cases hW : W = 0
    · have : R = 0 := le_antisymm (hW ▸ hRW) hR0
      simp only [hW, ne_eq, not_true_eq_false, and_false, if_false, sum_const_zero, add_zero]
      simp only [R] at this; linarith
    · have : ∑ s, (if y s = θ ∧ W ≠ 0 then (u s - l s) * R / W else 0) = R := by
        rw [show (fun s => if y s = θ ∧ W ≠ 0 then (u s - l s) * R / W else 0) =
          fun s => (if y s = θ then u s - l s else 0) * (R / W) from funext fun s => by
            by_cases h : y s = θ <;> simp [h, hW, mul_div_assoc]]
        rw [← sum_mul, mul_div_cancel₀ _ hW]
      rw [this]; simp only [R]; ring
  · rw [hval s, if_pos h, if_neg (fun h' => (ne_of_lt h) h'.1), add_zero]
  · have h1 : ¬ y s < θ := not_lt.2 h.le
    rw [hval s, if_neg h1, if_neg (fun h' => (ne_of_gt h) h'.1), add_zero]

/-- Any threshold solution of the box problem minimizes the linear objective. -/
theorem box_opt {S : Type*} [Fintype S] (l u e e' x : S → ℝ) (θ : ℝ)
    (h1 : ∀ s, x s < θ → e s = u s) (h2 : ∀ s, θ < x s → e s = l s)
    (he' : ∀ s, l s ≤ e' s ∧ e' s ≤ u s) (hsum : ∑ s, e s = ∑ s, e' s) :
    ∑ s, e s * x s ≤ ∑ s, e' s * x s := by
  have key : ∑ s, (e' s - e s) * x s = ∑ s, (e' s - e s) * (x s - θ) := by
    have : ∑ s, (e' s - e s) * θ = 0 := by rw [← sum_mul, sum_sub_distrib, hsum, sub_self, zero_mul]
    rw [← sub_eq_zero, ← sum_sub_distrib, ← this]
    exact sum_congr rfl fun s _ => by ring
  have hnn : 0 ≤ ∑ s, (e' s - e s) * (x s - θ) := sum_nonneg fun s _ => by
    rcases lt_trichotomy (x s) θ with h | h | h
    · rw [h1 s h]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(he' s).2]) (by linarith)
    · simp [h]
    · rw [h2 s h]; exact mul_nonneg (by linarith [(he' s).1]) (by linarith)
  have : ∑ s, e' s * x s - ∑ s, e s * x s = ∑ s, (e' s - e s) * x s := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  linarith

end Exec

end RobustVI
