import RobustVI.Basic

/-!
# Operationalizing the sound operator (Section 4)

* Theorem C.1 / Theorem 4.1: the escape oracle (O2) reduces to the continuation-value oracle (O1).
* Algorithm 1 (`applyA`) and its correctness, Theorem 4.2 (`applyA_eq`), via the round
  invariant (Lemmas 4.3 and 4.4).
-/

open Finset

open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

namespace RobustVI

variable {S Act : Type*} [Fintype S]

namespace RMDP

variable (M : RMDP S Act)

/-- Indicator of leaving `T`: `[s ∉ T]`. -/
def indic (T : Set S) (s : S) : ℝ := if s ∈ T then 0 else 1

/-- **Theorem C.1.** Nature can stay inside `T` iff the worst-case probability of leaving is 0. -/
theorem exists_supp_subset_iff (s : S) (a : Act) (T : Set S) :
    (∃ δ ∈ M.P s a, supp δ ⊆ T) ↔ M.q (indic T) s a = 0 := by
  have hnn : 0 ≤ indic T := fun t => by unfold indic; split_ifs <;> norm_num
  constructor
  · rintro ⟨δ, hδ, hsub⟩
    refine le_antisymm ((M.q_le hδ).trans (le_of_eq ?_)) (M.q_nonneg hnn s a)
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : δ t = 0
    · simp [ht]
    · simp [indic, hsub ht]
  · intro h0
    obtain ⟨δ, hδ, he, -⟩ := M.exists_min (indic T) s a
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hd := M.P_dist s a δ hδ
    have := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hd.1 t) (hnn t)).1
      (he.trans h0) t (mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · by_contra hT; simp [indic, hT] at h

/-- **Theorem 4.1.** `s` `λ`-escapes `T` iff some action guarantees `λ` and has a positive
worst-case probability of leaving `T`. -/
theorem escapes_iff (x : S → ℝ) (lam : ℝ) (T : Set S) (s : S) :
    M.Escapes x lam T s ↔ ∃ a, lam ≤ M.q x s a ∧ 0 < M.q (indic T) s a := by
  have hnn : 0 ≤ indic T := fun t => by unfold indic; split_ifs <;> norm_num
  refine exists_congr fun a => and_congr Iff.rfl ?_
  rw [← not_iff_not, not_lt, not_forall]
  simp only [not_imp, not_not, exists_prop]
  rw [M.exists_supp_subset_iff]
  exact ⟨fun h => h.le, fun h => le_antisymm h (M.q_nonneg hnn s a)⟩

variable [Fintype Act] [Nonempty Act]

/-! ### Algorithm 1 -/

/-- Lines 7–8 of Algorithm 1: while some `s ∈ T` `λ`-escapes `T`, set `v(s) ← λ` and remove
`s` from `T`. The escaping state is chosen arbitrarily (via `Classical.choose`). -/
def sweep (x : S → ℝ) (lam : ℝ) (T : Finset S) (v : S → ℝ) : S → ℝ :=
  if h : ∃ s ∈ T, M.Escapes x lam ↑T s then
    sweep x lam (T.erase (Classical.choose h)) (Function.update v (Classical.choose h) lam)
  else v
termination_by T.card
decreasing_by exact card_erase_lt_of_mem (Classical.choose_spec h).1

/-- Lines 2–4: initialization and the standard robust update outside `Z`. -/
def initV (x : S → ℝ) (s : S) : ℝ := if M.r s = 0 then 0 else M.B x s

/-- One round of the sweep (lines 6–8) at threshold `λ`. -/
def round (x : S → ℝ) (v : S → ℝ) (lam : ℝ) : S → ℝ :=
  M.sweep x lam (univ.filter fun s => M.r s = 0 ∧ v s < lam) v

/-- The thresholds `Q_x` in decreasing order (line 5). -/
def thresholds (x : S → ℝ) : List ℝ := ((M.Qset x).sort (· ≤ ·)).reverse

/-- **Algorithm 1** (`Apply_𝒜`). -/
def applyA (x : S → ℝ) : S → ℝ := (M.thresholds x).foldl (M.round x) (M.initV x)

/-- Effect of the while loop: exactly the states of `T` outside the largest trap are promoted. -/
theorem sweep_eq (x : S → ℝ) (lam : ℝ) :
    ∀ (T : Finset S) (v : S → ℝ), M.trapSet x lam ⊆ ↑T → ↑T ⊆ M.Z →
      ∀ t, M.sweep x lam T v t = if t ∈ T ∧ t ∉ M.trapSet x lam then lam else v t := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro v htrap hZ t
  rw [sweep]
  split_ifs with h hc hc
  · set s := Classical.choose h
    obtain ⟨hsT, hesc⟩ := Classical.choose_spec h
    have hs_nt : s ∉ M.trapSet x lam := fun hs =>
      (M.trapSet_isTrap x lam).2 s hs (hesc.anti M htrap)
    rw [ih _ (erase_ssubset hsT) _ (fun u hu => mem_erase.2
      ⟨fun he => hs_nt (by rw [he] at hu; exact hu), htrap hu⟩) (fun u hu => hZ (mem_of_mem_erase hu)) t]
    by_cases hts : t = s
    · subst hts
      rw [if_neg (fun h' => (mem_erase.1 h'.1).1 rfl), Function.update_self]
    · rw [if_pos ⟨mem_erase.2 ⟨hts, hc.1⟩, hc.2⟩]
  · set s := Classical.choose h
    obtain ⟨hsT, hesc⟩ := Classical.choose_spec h
    rw [ih _ (erase_ssubset hsT) _ (fun u hu => mem_erase.2 ⟨fun he => ?_, htrap hu⟩)
      (fun u hu => hZ (mem_of_mem_erase hu)) t]
    · by_cases hts : t = s
      · subst hts
        exact absurd ⟨hsT, fun hs => (M.trapSet_isTrap x lam).2 _ hs (hesc.anti M htrap)⟩ hc
      · rw [if_neg (fun h' => hc ⟨mem_of_mem_erase h'.1, h'.2⟩), Function.update_of_ne hts]
    · subst he
      exact (M.trapSet_isTrap x lam).2 _ hu (hesc.anti M htrap)
  · exfalso
    push_neg at h
    have : M.IsTrap x lam ↑T := ⟨hZ, fun s hs => h s hs⟩
    exact hc.2 (M.subset_trapSet this hc.1)
  · rfl

/-- **Lemmas 4.3 / 4.4 (round invariant).** Before the `λ`-round every zero-reward state
holds `𝒜(x)(s)` if that exceeds `λ` and `0` otherwise; afterwards the same holds with `≥ λ`.
In particular the states left in `T` are exactly `𝒯_x^λ = {s ∈ Z | 𝒜(x)(s) < λ}`. -/
theorem round_spec (x : S → ℝ) (v : S → ℝ) (lam : ℝ)
    (hv : ∀ s ∈ M.Z, v s = if lam < M.Aop x s then M.Aop x s else 0) :
    (∀ s ∈ M.Z, M.round x v lam s = if lam ≤ M.Aop x s then M.Aop x s else 0) ∧
      (∀ s ∉ M.Z, M.round x v lam s = v s) := by
  set T0 := univ.filter fun s => M.r s = 0 ∧ v s < lam
  have hT0Z : (↑T0 : Set S) ⊆ M.Z := fun s hs => (mem_filter.1 hs).2.1
  by_cases hl : 0 < lam
  · have htrap : M.trapSet x lam ⊆ ↑T0 := by
      intro s hs
      have hsZ := M.trapSet_subset_Z x lam hs
      have hlt := (M.mem_trapSet_iff hsZ hl).1 hs
      refine mem_filter.2 ⟨mem_univ _, hsZ, ?_⟩
      rw [hv s hsZ, if_neg (not_lt.2 hlt.le)]; exact hl
    have hsw := M.sweep_eq x lam T0 v htrap hT0Z
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [round, hsw s]
      have hA := M.Aop_nonneg_of_Z x hs
      have hmemT : s ∈ T0 ↔ M.Aop x s ≤ lam := by
        rw [mem_filter, hv s hs]
        constructor
        · rintro ⟨-, -, h⟩
          split_ifs at h with h'
          · linarith
          · exact not_lt.1 h'
        · intro h; refine ⟨mem_univ _, hs, ?_⟩; rw [if_neg (not_lt.2 h)]; exact hl
      have hmemtr : s ∈ M.trapSet x lam ↔ M.Aop x s < lam := M.mem_trapSet_iff hs hl
      by_cases h1 : M.Aop x s = lam
      · rw [if_pos ⟨hmemT.2 h1.le, fun h => (hmemtr.1 h).ne h1⟩, if_pos h1.ge, h1]
      · rw [if_neg (fun h => h1 (le_antisymm (hmemT.1 h.1)
          (not_lt.1 fun h' => h.2 (hmemtr.2 h')))), hv s hs]
        split_ifs <;> first | rfl | linarith | exact absurd (le_antisymm (not_lt.1 ‹_›) ‹_›) h1
    · rw [round, hsw s, if_neg (fun h => hs (hT0Z h.1))]
  · have hT0 : T0 = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨-, hsZ, hlt⟩ := mem_filter.1 hs
      have := hv s hsZ
      have hA := M.Aop_nonneg_of_Z x hsZ
      split_ifs at this <;> linarith
    have hsw : M.round x v lam = v := by
      show M.sweep x lam T0 v = v
      rw [hT0, sweep, dif_neg (by simp)]
    rw [hsw]
    refine ⟨fun s hs => ?_, fun _ _ => rfl⟩
    have hA := M.Aop_nonneg_of_Z x hs
    rw [hv s hs]
    split_ifs <;> first | rfl | linarith

/-- The fold over the remaining thresholds computes `𝒜(x)`. -/
theorem foldl_round (x : S → ℝ) :
    ∀ (l : List ℝ) (v : S → ℝ) (c : ℝ), l.Pairwise (· > ·) →
      (∀ μ ∈ l, μ ∈ M.Qset x ∧ μ < c) → (∀ μ ∈ M.Qset x, μ < c → μ ∈ l) →
      (∀ s ∈ M.Z, v s = if c ≤ M.Aop x s then M.Aop x s else 0) →
      (∀ s ∉ M.Z, v s = M.B x s) →
      l.foldl (M.round x) v = M.Aop x := by
  intro l
  induction l with
  | nil =>
    intro v c _ _ hQ hvZ hvN
    funext s
    simp only [List.foldl_nil]
    by_cases hs : s ∈ M.Z
    · rw [hvZ s hs]
      split_ifs with h
      · rfl
      · rcases M.Aop_mem_Qset x hs with h0 | hQs
        · exact h0.symm
        · exact absurd (hQ _ hQs (not_le.1 h)) (by simp)
    · rw [hvN s hs, Aop_of_not_Z M hs]
  | cons lam l ih =>
    intro v c hpw hl hQ hvZ hvN
    rw [List.foldl_cons]
    obtain ⟨hlam_gt, hpw'⟩ := List.pairwise_cons.1 hpw
    have hlamQ := hl lam List.mem_cons_self
    have hpre : ∀ s ∈ M.Z, v s = if lam < M.Aop x s then M.Aop x s else 0 := by
      intro s hs
      rw [hvZ s hs]
      by_cases hc : c ≤ M.Aop x s
      · rw [if_pos hc, if_pos (hlamQ.2.trans_le hc)]
      · rw [if_neg hc]
        by_cases hlt : lam < M.Aop x s
        · rcases M.Aop_mem_Qset x hs with h0 | hQs
          · rw [if_pos hlt, h0]
          · rcases List.mem_cons.1 (hQ _ hQs (not_le.1 hc)) with he | hm
            · exact absurd he (ne_of_gt hlt)
            · exact absurd (hlam_gt _ hm) (not_lt.2 hlt.le)
        · rw [if_neg hlt]
    obtain ⟨hZ', hN'⟩ := M.round_spec x v lam hpre
    refine ih _ lam hpw' (fun μ hμ => ⟨(hl μ (List.mem_cons_of_mem _ hμ)).1, hlam_gt μ hμ⟩)
      (fun μ hμ hlt => ?_) hZ' (fun s hs => (hN' s hs).trans (hvN s hs))
    rcases List.mem_cons.1 (hQ μ hμ (hlt.trans hlamQ.2)) with he | hm
    · exact absurd he (ne_of_lt hlt)
    · exact hm

/-- **Theorem 4.2.** Algorithm 1 computes the sound operator: `Apply_𝒜(x) = 𝒜(x)`. -/
theorem applyA_eq (x : S → ℝ) : M.applyA x = M.Aop x := by
  set c := (insert 0 (M.Qset x)).max' (insert_nonempty _ _) + 1
  have hc : ∀ μ ∈ M.Qset x, μ < c := fun μ hμ =>
    by linarith [(insert 0 (M.Qset x)).le_max' μ (mem_insert_of_mem hμ)]
  have hpw : (M.thresholds x).Pairwise (· > ·) := by
    rw [thresholds, List.pairwise_reverse]
    exact (sortedLT_sort _).pairwise
  refine M.foldl_round x _ _ c hpw (fun μ hμ => ?_) (fun μ hμ _ => ?_) (fun s hs => ?_)
    (fun s hs => ?_)
  · have : μ ∈ M.Qset x := by simpa [thresholds] using hμ
    exact ⟨this, hc μ this⟩
  · simpa [thresholds] using hμ
  · have hlt : M.Aop x s < c := by
      rcases M.Aop_mem_Qset x hs with h0 | hQs
      · rw [h0]; linarith [(insert 0 (M.Qset x)).le_max' 0 (mem_insert_self _ _)]
      · exact hc _ hQs
    rw [initV, if_pos (show M.r s = 0 from hs), if_neg (not_le.2 hlt)]
  · rw [initV, if_neg (show ¬ M.r s = 0 from hs)]

end RMDP

end RobustVI
