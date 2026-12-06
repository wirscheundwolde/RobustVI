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
`s` from `T`. One fixed run, choosing the escaping state via `Classical.choose`; `SweepRun` below
captures all runs. -/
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

/-- All runs of the while loop (lines 7–8): any escaping state may be promoted next. -/
inductive SweepRun (x : S → ℝ) (lam : ℝ) : Finset S → (S → ℝ) → (S → ℝ) → Prop
  | done {T : Finset S} {v : S → ℝ} : (¬ ∃ s ∈ T, M.Escapes x lam ↑T s) → SweepRun x lam T v v
  | step {T : Finset S} {v w : S → ℝ} (s : S) : s ∈ T → M.Escapes x lam ↑T s →
      SweepRun x lam (T.erase s) (Function.update v s lam) w → SweepRun x lam T v w

/-- All runs of lines 5–8 over a list of thresholds. -/
inductive FoldRun (x : S → ℝ) : List ℝ → (S → ℝ) → (S → ℝ) → Prop
  | nil {v : S → ℝ} : FoldRun x [] v v
  | cons {lam : ℝ} {l : List ℝ} {v w u : S → ℝ} :
      M.SweepRun x lam (univ.filter fun s => M.r s = 0 ∧ v s < lam) v w →
      FoldRun x l w u → FoldRun x (lam :: l) v u

/-- `u` is a possible output of Algorithm 1 (for some resolution of the choice in line 7). -/
def IsRunOfApplyA (x u : S → ℝ) : Prop := M.FoldRun x (M.thresholds x) (M.initV x) u

/-- The deterministic `sweep` is one of the runs. -/
theorem sweep_run (x : S → ℝ) (lam : ℝ) :
    ∀ (T : Finset S) (v : S → ℝ), M.SweepRun x lam T v (M.sweep x lam T v) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro v
  rw [sweep]
  split_ifs with h
  · exact .step _ (Classical.choose_spec h).1 (Classical.choose_spec h).2
      (ih _ (erase_ssubset (Classical.choose_spec h).1) _)
  · exact .done h

/-- Effect of any run of the while loop: exactly the states of `T` outside the largest trap
are promoted. -/
theorem sweepRun_eq {x : S → ℝ} {lam : ℝ} {T : Finset S} {v w : S → ℝ}
    (h : M.SweepRun x lam T v w) : M.trapSet x lam ⊆ ↑T → ↑T ⊆ M.Z →
      ∀ t, w t = if t ∈ T ∧ t ∉ M.trapSet x lam then lam else v t := by
  induction h with
  | done hno =>
    intro htrap hZ t
    rw [ite_eq_right]
    rintro ⟨htT, htn⟩
    push Not at hno
    exact htn (M.subset_trapSet ⟨hZ, fun s hs => hno s hs⟩ htT)
  | @step T v w s hsT hesc _ ih =>
    intro htrap hZ t
    have hs_nt : s ∉ M.trapSet x lam := fun hs =>
      (M.trapSet_isTrap x lam).2 s hs (hesc.anti M htrap)
    rw [ih (fun u hu => mem_erase.2 ⟨fun he => hs_nt (by rw [he] at hu; exact hu), htrap hu⟩)
      (fun u hu => hZ (mem_of_mem_erase hu)) t]
    by_cases hts : t = s
    · subst hts
      rw [ite_eq_right (fun h' => (mem_erase.1 h'.1).1 rfl), Function.update_self,
        ite_eq_left ⟨hsT, hs_nt⟩]
    · rw [Function.update_of_ne hts]
      simp only [mem_erase, hts, ne_eq, not_false_eq_true, true_and]

/-- **Lemmas 4.3 / 4.4 (round invariant).** Before the `λ`-round every zero-reward state
holds `𝒜(x)(s)` if that exceeds `λ` and `0` otherwise; afterwards the same holds with `≥ λ`.
In particular the states left in `T` are exactly `𝒯_x^λ = {s ∈ Z | 𝒜(x)(s) < λ}`. -/
theorem round_spec (x : S → ℝ) (v w : S → ℝ) (lam : ℝ)
    (hv : ∀ s ∈ M.Z, v s = if lam < M.Aop x s then M.Aop x s else 0)
    (hw : M.SweepRun x lam (univ.filter fun s => M.r s = 0 ∧ v s < lam) v w) :
    (∀ s ∈ M.Z, w s = if lam ≤ M.Aop x s then M.Aop x s else 0) ∧
      (∀ s ∉ M.Z, w s = v s) := by
  set T0 := univ.filter fun s => M.r s = 0 ∧ v s < lam
  have hT0Z : (↑T0 : Set S) ⊆ M.Z := fun s hs => (mem_filter.1 hs).2.1
  by_cases hl : 0 < lam
  · have htrap : M.trapSet x lam ⊆ ↑T0 := by
      intro s hs
      have hsZ := M.trapSet_subset_Z x lam hs
      have hlt := (M.mem_trapSet_iff hsZ hl).1 hs
      refine mem_filter.2 ⟨mem_univ _, hsZ, ?_⟩
      rw [hv s hsZ, ite_eq_right (not_lt.2 hlt.le)]; exact hl
    have hsw := M.sweepRun_eq hw htrap hT0Z
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [hsw s]
      have hA := M.Aop_nonneg_of_Z x hs
      have hmemT : s ∈ T0 ↔ M.Aop x s ≤ lam := by
        rw [mem_filter, hv s hs]
        constructor
        · rintro ⟨-, -, h⟩
          split_ifs at h with h'
          · linarith
          · exact not_lt.1 h'
        · intro h; refine ⟨mem_univ _, hs, ?_⟩; rw [ite_eq_right (not_lt.2 h)]; exact hl
      have hmemtr : s ∈ M.trapSet x lam ↔ M.Aop x s < lam := M.mem_trapSet_iff hs hl
      by_cases h1 : M.Aop x s = lam
      · rw [ite_eq_left ⟨hmemT.2 h1.le, fun h => (hmemtr.1 h).ne h1⟩, ite_eq_left h1.ge, h1]
      · rw [ite_eq_right (fun h => h1 (le_antisymm (hmemT.1 h.1)
          (not_lt.1 fun h' => h.2 (hmemtr.2 h')))), hv s hs]
        split_ifs <;> first | rfl | linarith | exact absurd (le_antisymm (not_lt.1 ‹_›) ‹_›) h1
    · rw [hsw s, ite_eq_right (fun h => hs (hT0Z h.1))]
  · have hT0 : T0 = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨-, hsZ, hlt⟩ := mem_filter.1 hs
      have := hv s hsZ
      have hA := M.Aop_nonneg_of_Z x hsZ
      split_ifs at this <;> linarith
    have hsw : w = v := by
      rw [hT0] at hw
      cases hw with
      | done _ => rfl
      | step s hs _ _ => simp at hs
    rw [hsw]
    refine ⟨fun s hs => ?_, fun _ _ => rfl⟩
    have hA := M.Aop_nonneg_of_Z x hs
    rw [hv s hs]
    split_ifs <;> first | rfl | linarith

/-- Every run over the remaining thresholds computes `𝒜(x)`. -/
theorem foldRun_eq (x : S → ℝ) :
    ∀ (l : List ℝ) (v u : S → ℝ) (c : ℝ), M.FoldRun x l v u → l.Pairwise (· > ·) →
      (∀ μ ∈ l, μ ∈ M.Qset x ∧ μ < c) → (∀ μ ∈ M.Qset x, μ < c → μ ∈ l) →
      (∀ s ∈ M.Z, v s = if c ≤ M.Aop x s then M.Aop x s else 0) →
      (∀ s ∉ M.Z, v s = M.B x s) →
      u = M.Aop x := by
  intro l
  induction l with
  | nil =>
    intro v u c hrun _ _ hQ hvZ hvN
    cases hrun
    funext s
    by_cases hs : s ∈ M.Z
    · rw [hvZ s hs]
      split_ifs with h
      · rfl
      · rcases M.Aop_mem_Qset x hs with h0 | hQs
        · exact h0.symm
        · exact absurd (hQ _ hQs (not_le.1 h)) (by simp)
    · rw [hvN s hs, Aop_of_not_Z M hs]
  | cons lam l ih =>
    intro v u c hrun hpw hl hQ hvZ hvN
    obtain _ | ⟨hsw, hrest⟩ := hrun
    obtain ⟨hlam_gt, hpw'⟩ := List.pairwise_cons.1 hpw
    have hlamQ := hl lam List.mem_cons_self
    have hpre : ∀ s ∈ M.Z, v s = if lam < M.Aop x s then M.Aop x s else 0 := by
      intro s hs
      rw [hvZ s hs]
      by_cases hc : c ≤ M.Aop x s
      · rw [ite_eq_left hc, ite_eq_left (hlamQ.2.trans_le hc)]
      · rw [ite_eq_right hc]
        by_cases hlt : lam < M.Aop x s
        · rcases M.Aop_mem_Qset x hs with h0 | hQs
          · rw [ite_eq_left hlt, h0]
          · rcases List.mem_cons.1 (hQ _ hQs (not_le.1 hc)) with he | hm
            · exact absurd he (ne_of_gt hlt)
            · exact absurd (hlam_gt _ hm) (not_lt.2 hlt.le)
        · rw [ite_eq_right hlt]
    obtain ⟨hZ', hN'⟩ := M.round_spec x v _ lam hpre hsw
    refine ih _ _ lam hrest hpw' (fun μ hμ => ⟨(hl μ (List.mem_cons_of_mem _ hμ)).1, hlam_gt μ hμ⟩)
      (fun μ hμ hlt => ?_) hZ' (fun s hs => (hN' s hs).trans (hvN s hs))
    rcases List.mem_cons.1 (hQ μ hμ (hlt.trans hlamQ.2)) with he | hm
    · exact absurd he (ne_of_lt hlt)
    · exact hm

/-- The deterministic implementation `applyA` is one of the runs. -/
theorem foldl_run (x : S → ℝ) :
    ∀ (l : List ℝ) (v : S → ℝ), M.FoldRun x l v (l.foldl (M.round x) v) := by
  intro l
  induction l with
  | nil => intro v; exact .nil
  | cons lam l ih => intro v; exact .cons (M.sweep_run x lam _ v) (ih _)

/-- Every run over any strictly decreasing enumeration of `Q_x` computes `𝒜(x)`. -/
theorem foldRun_list_eq {x u : S → ℝ} (l : List ℝ) (hpw : l.Pairwise (· > ·))
    (hmem : ∀ μ, μ ∈ l ↔ μ ∈ M.Qset x) (h : M.FoldRun x l (M.initV x) u) : u = M.Aop x := by
  set c := (insert 0 (M.Qset x)).max' (insert_nonempty _ _) + 1
  have hc : ∀ μ ∈ M.Qset x, μ < c := fun μ hμ =>
    by linarith [(insert 0 (M.Qset x)).le_max' μ (mem_insert_of_mem hμ)]
  refine M.foldRun_eq x _ _ _ c h hpw (fun μ hμ => ?_) (fun μ hμ _ => (hmem μ).2 hμ)
    (fun s hs => ?_) (fun s hs => ?_)
  · exact ⟨(hmem μ).1 hμ, hc μ ((hmem μ).1 hμ)⟩
  · have hlt : M.Aop x s < c := by
      rcases M.Aop_mem_Qset x hs with h0 | hQs
      · rw [h0]; linarith [(insert 0 (M.Qset x)).le_max' 0 (mem_insert_self _ _)]
      · exact hc _ hQs
    rw [initV, ite_eq_left (show M.r s = 0 from hs), ite_eq_right (not_le.2 hlt)]
  · rw [initV, ite_eq_right (show ¬ M.r s = 0 from hs)]

/-- **Theorem 4.2**, for every run of Algorithm 1 (every order of promotions in line 7). -/
theorem applyA_run_eq {x u : S → ℝ} (h : M.IsRunOfApplyA x u) : u = M.Aop x := by
  refine M.foldRun_list_eq _ ?_ (fun μ => by simp [thresholds]) h
  rw [thresholds, List.pairwise_reverse]
  exact (sortedLT_sort _).pairwise

/-- **Theorem 4.2.** Algorithm 1 computes the sound operator: `Apply_𝒜(x) = 𝒜(x)`. -/
theorem applyA_eq (x : S → ℝ) : M.applyA x = M.Aop x :=
  M.applyA_run_eq (M.foldl_run x _ _)

end RMDP

end RobustVI
