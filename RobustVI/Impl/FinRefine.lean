import RobustVI.Impl.Refine
import RobustVI.Impl.FinCore
import RobustVI.Finite

/-!
# Correctness of the finiteness check

`Oracle.finCheck_spec`: for a correct, local oracle, `finCheck` returns `some b` with
`b = true ↔ FiniteValue`. The run produces the certificates of `RobustVI.Finite`: removal stages
(`FinCert`) when the candidate set empties, attractor ranks (`InfCert`) otherwise.
-/

open Finset

namespace RobustVI.Impl

open Exec

variable {n m : ℕ}

lemma foldr_add_eq_sum (f : Fin n → ℕ) :
    (List.finRange n).foldr (fun s acc => f s + acc) 0 = ∑ s, f s := by
  have : ∀ l : List (Fin n), l.foldr (fun s acc => f s + acc) 0 = (l.map f).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  rw [this, ← List.ofFn_eq_map, List.sum_ofFn]

namespace Oracle

variable [NeZero m] (O : Oracle n m)

/-! ### Oracle calls on 0/1 vectors -/

lemma calq_cast {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (cv : Vector ℚ n)
    (s : Fin n) (a : Fin m) : (O.calq cv s a : ℝ) = M.q (toR (get cv)) s a := by
  have := hO.2 (get cv) s a
  rwa [spec_calq] at this

lemma toR_bin {cv : Vector ℚ n} (hc : Bin cv) :
    toR (get cv) = RMDP.indic {t : Fin n | cv[t] = 0} := by
  funext t
  rcases hc t with h | h <;> simp only [Fin.getElem_fin] at h <;> simp [RMDP.indic, h]

/-- Hitting: every distribution reaches a state with `cv ≠ 0` (Theorem 4.1). -/
lemma pos_calq_iff {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) {cv : Vector ℚ n}
    (hc : Bin cv) (s : Fin n) (a : Fin m) :
    0 < O.calq cv s a ↔ ∀ δ ∈ M.P s a, ∃ t ∈ supp δ, cv[t] ≠ 0 := by
  have hnn : 0 ≤ RMDP.indic {t : Fin n | cv[t] = 0} := fun t => by
    unfold RMDP.indic; split_ifs <;> norm_num
  rw [← Rat.cast_pos (K := ℝ), O.calq_cast hO, toR_bin hc]
  constructor
  · intro h δ hδ
    by_contra hne
    push Not at hne
    have := (M.exists_supp_subset_iff s a {t : Fin n | cv[t] = 0}).1 ⟨δ, hδ, fun t ht => hne t ht⟩
    linarith
  · intro h
    refine lt_of_le_of_ne (M.q_nonneg hnn s a) fun h0 => ?_
    obtain ⟨δ, hδ, hsub⟩ := (M.exists_supp_subset_iff s a _).2 h0.symm
    obtain ⟨t, ht, hct⟩ := h δ hδ
    exact hct (hsub ht)

lemma exists_supp_of_calq_nonpos {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {cv : Vector ℚ n} (hc : Bin cv) {s : Fin n} {a : Fin m} (h : O.calq cv s a ≤ 0) :
    ∃ δ ∈ M.P s a, ∀ t ∈ supp δ, cv[t] = 0 := by
  have := mt (O.pos_calq_iff hO hc s a).2 (not_lt.2 h)
  push Not at this
  exact this

lemma toR_ind01 (C : Vector Bool n) :
    toR (get (ind01 C)) = fun t => if t ∈ {u : Fin n | C[u] = true} then 1 else 0 := by
  funext t
  by_cases h : C[t] = true
  · simp only [Fin.getElem_fin] at h; simp [ind01, h]
  · simp only [Fin.getElem_fin] at h; simp [ind01, h]

/-- The safety table. -/
lemma safeTab_iff {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (C : Vector Bool n)
    (s : Fin n) (a : Fin m) :
    (O.safeTab C)[s][a] = true ↔ ∀ δ ∈ M.P s a, supp δ ⊆ {u : Fin n | C[u] = true} := by
  rw [show (O.safeTab C)[s][a] = decide (1 ≤ O.calq (ind01 C) s a) by simp [safeTab, Fin.eta],
    decide_eq_true_eq]
  rw [← M.one_le_q_iff, ← Rat.cast_le (K := ℝ), Rat.cast_one, O.calq_cast hO, toR_ind01]
  convert Iff.rfl

omit [NeZero m] in
lemma posStates_iff {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (s : Fin n) :
    O.posStates[s] = true ↔ 0 < M.r s := by
  rw [show O.posStates[s] = decide (0 < O.rq[s]) by simp [posStates], decide_eq_true_eq]
  rw [hO.1 s, spec_rq, Rat.cast_pos]


omit [NeZero m] in
lemma vset_get {α : Type} (v : Vector α n) (s t : Fin n) (y : α) :
    (v.set s.val y s.isLt)[t] = if s = t then y else v[t] := by
  rw [Fin.getElem_fin, Vector.getElem_set]
  by_cases h : s = t
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

/-! ### The worklist attractor -/

theorem attract_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) (safe : Vector (Vector Bool m) n) :
    ∀ (k : ℕ) (pend : List (Fin n × Fin m)) (cv : Vector ℚ n) (rk : Vector ℕ n) (cnt : ℕ)
      (cv' : Vector ℚ n) (rk' : Vector ℕ n),
      O.attract aff safe k pend cv rk cnt = some (cv', rk') → Bin cv →
      (∀ t : Fin n, rk[t] < cnt) →
      (∀ (s : Fin n) (a : Fin m), cv[s] = 0 → safe[s][a] = true → 0 < O.calq cv s a →
        (s, a) ∈ pend) →
      Bin cv' ∧ (∀ s : Fin n, cv[s] ≠ 0 → cv'[s] = cv[s] ∧ rk'[s] = rk[s]) ∧
      (∀ (s : Fin n) (a : Fin m), cv'[s] = 0 → safe[s][a] = true → O.calq cv' s a ≤ 0) ∧
      (∀ s : Fin n, cv[s] = 0 → cv'[s] ≠ 0 → ∃ a : Fin m, safe[s][a] = true ∧
        ∀ δ ∈ M.P s a, ∃ t ∈ supp δ, cv'[t] ≠ 0 ∧ rk'[t] < rk'[s])
  | 0, _, _, _, _, _, _, h, _, _, _ => by simp [attract] at h
  | k + 1, [], cv, rk, cnt, cv', rk', h, hc, _, hp => by
    simp only [attract, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc, fun _ _ => ⟨rfl, rfl⟩,
      fun s a h1 h2 => not_lt.1 fun h3 => by simpa using hp s a h1 h2 h3,
      fun _ h1 h2 => absurd h1 h2⟩
  | k + 1, (s, a) :: rest, cv, rk, cnt, cv', rk', h, hc, hrk, hp => by
    simp only [attract] at h
    split_ifs at h with hcond
    · obtain ⟨hcs, hsf, hpos⟩ := hcond
      have hc1 : ∀ t, (cv.set s.val 1 s.isLt)[t] = if s = t then 1 else cv[t] :=
        fun t => vset_get cv s t 1
      have hr1 : ∀ t, (rk.set s.val cnt s.isLt)[t] = if s = t then cnt else rk[t] :=
        fun t => vset_get rk s t cnt
      have hbin1 : Bin (cv.set s.val 1 s.isLt) := fun t => by
        rw [hc1]; split_ifs
        · exact Or.inr rfl
        · exact hc t
      have hrk1 : ∀ t : Fin n, (rk.set s.val cnt s.isLt)[t] < cnt + 1 := fun t => by
        rw [hr1]; split_ifs
        · omega
        · have := hrk t; omega
      have hp1 : ∀ (p : Fin n) (b : Fin m), (cv.set s.val 1 s.isLt)[p] = 0 → safe[p][b] = true →
          0 < O.calq (cv.set s.val 1 s.isLt) p b →
          (p, b) ∈ ((aff[s.val]?).getD []).filter (fun p => decide
            ((cv.set s.val 1 s.isLt)[p.1] = 0 ∧ safe[p.1][p.2] = true)) ++ rest := by
        intro p b h1 h2 h3
        have hps : s ≠ p := by
          rintro rfl; rw [hc1, ite_eq_left rfl] at h1; exact one_ne_zero h1
        by_cases hm : (p, b) ∈ (aff[s.val]?).getD []
        · exact List.mem_append_left _ (List.mem_filter.2 ⟨hm, decide_eq_true ⟨h1, h2⟩⟩)
        · refine List.mem_append_right _ ?_
          have heq : O.calq cv p b = O.calq (cv.set s.val 1 s.isLt) p b :=
            hloc cv _ s p b (fun u hu => by rw [hc1, ite_eq_right (Ne.symm hu)]) hm
          have hcp : cv[p] = 0 := by rw [hc1, ite_eq_right hps] at h1; exact h1
          rcases List.mem_cons.1 (hp p b hcp h2 (heq ▸ h3)) with h' | h'
          · exact absurd (congrArg Prod.fst h').symm hps
          · exact h'
      obtain ⟨hbin', hpres, hend, hwit⟩ :=
        attract_spec hO hloc safe k _ _ _ _ cv' rk' h hbin1 hrk1 hp1
      refine ⟨hbin', fun t ht => ?_, hend, fun t h1 h2 => ?_⟩
      · have hst : s ≠ t := by rintro rfl; exact ht hcs
        obtain ⟨e1, e2⟩ := hpres t (by rw [hc1, ite_eq_right hst]; exact ht)
        rw [e1, e2, hc1, ite_eq_right hst, hr1, ite_eq_right hst]
        exact ⟨rfl, rfl⟩
      · by_cases hst : s = t
        · subst hst
          refine ⟨a, hsf, fun δ hδ => ?_⟩
          obtain ⟨u, hu, hcu⟩ := (O.pos_calq_iff hO hc s a).1 hpos δ hδ
          have hsu : s ≠ u := by rintro rfl; exact hcu hcs
          obtain ⟨e1, e2⟩ := hpres u (by rw [hc1, ite_eq_right hsu]; exact hcu)
          obtain ⟨-, e4⟩ := hpres s (by rw [hc1, ite_eq_left rfl]; exact one_ne_zero)
          refine ⟨u, hu, by rw [e1, hc1, ite_eq_right hsu]; exact hcu, ?_⟩
          rw [e2, e4, hr1, hr1, ite_eq_right hsu, ite_eq_left rfl]
          exact hrk u
        · exact hwit t (by rw [hc1, ite_eq_right hst]; exact h1) h2
    · have hp' : ∀ (p : Fin n) (b : Fin m), cv[p] = 0 → safe[p][b] = true →
          0 < O.calq cv p b → (p, b) ∈ rest := by
        intro p b h1 h2 h3
        rcases List.mem_cons.1 (hp p b h1 h2 h3) with h' | h'
        · simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact absurd ⟨h1, h2, h3⟩ hcond
        · exact h'
      exact attract_spec hO hloc safe k rest cv rk cnt cv' rk' h hc hrk hp'

/-- `|aff[t]|`. -/
def affLen (aff : Array (List (Fin n × Fin m))) (t : Fin n) : ℕ := ((aff[t.val]?).getD []).length

omit [NeZero m] in
lemma affSize_eq (aff : Array (List (Fin n × Fin m))) : affSize aff = ∑ t, affLen aff t := by
  rw [affSize, foldr_add_eq_sum]; rfl

/-- The attractor's fuel suffices: each step either drops a pending pair or attracts a state,
which queues at most `|aff[s]|` pairs. -/
theorem attract_isSome {aff : Array (List (Fin n × Fin m))} (safe : Vector (Vector Bool m) n) :
    ∀ (k : ℕ) (pend : List (Fin n × Fin m)) (cv : Vector ℚ n) (rk : Vector ℕ n) (cnt : ℕ),
      pend.length + ∑ t, (if cv[t] = 0 then affLen aff t else 0) < k →
      (O.attract aff safe k pend cv rk cnt).isSome
  | 0, _, _, _, _, h => by omega
  | k + 1, [], _, _, _, _ => by simp [attract]
  | k + 1, (s, a) :: rest, cv, rk, cnt, h => by
    simp only [attract]
    split_ifs with hcond
    · apply attract_isSome
      have hc1 : ∀ t, (cv.set s.val 1 s.isLt)[t] = if s = t then 1 else cv[t] :=
        fun t => vset_get cv s t 1
      have hlen := List.length_filter_le (fun p => decide
        ((cv.set s.val 1 s.isLt)[p.1] = 0 ∧ safe[p.1][p.2] = true)) ((aff[s.val]?).getD [])
      have hsum : (∑ t, if (cv.set s.val 1 s.isLt)[t] = 0 then affLen aff t else 0) +
          affLen aff s = ∑ t, (if cv[t] = 0 then affLen aff t else 0) := by
        rw [← Finset.sum_erase_add _ _ (mem_univ s), ← Finset.sum_erase_add _ _ (mem_univ s)]
        rw [hc1 s, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left hcond.1, add_zero]
        congr 1
        exact sum_congr rfl fun t ht => by rw [hc1, ite_eq_right (Ne.symm (ne_of_mem_erase ht))]
      simp only [List.length_append, List.length_cons] at h ⊢
      have hL : affLen aff s = ((aff[s.val]?).getD []).length := rfl
      omega
    · apply attract_isSome
      simp only [List.length_cons] at h
      omega

/-! ### The outer loop -/

omit [NeZero m] in
lemma attrInit_get (pos C : Vector Bool n) (t : Fin n) :
    (attrInit pos C)[t] = if C[t] = true ∧ pos[t] = false then 0 else 1 := by
  simp [attrInit]

omit [NeZero m] in
lemma bin_attrInit (pos C : Vector Bool n) : Bin (attrInit pos C) := fun t => by
  rw [attrInit_get]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [NeZero m] in
lemma mem_attrPend (pos C : Vector Bool n) (safe : Vector (Vector Bool m) n) (s : Fin n)
    (a : Fin m) (h0 : (attrInit pos C)[s] = 0) (hs : safe[s][a] = true) :
    (s, a) ∈ attrPend pos C safe := by
  rw [attrInit_get] at h0
  split_ifs at h0 with hc
  · simp only [attrPend, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨s, ?_⟩
    rw [ite_eq_left hc]
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨a, hs, rfl⟩
  · exact absurd h0 one_ne_zero

omit [NeZero m] in
lemma ind01_get (C : Vector Bool n) (t : Fin n) :
    (ind01 C)[t] = if C[t] = true then 1 else 0 := by
  simp [ind01]

omit [NeZero m] in
lemma bin_ind01 (C : Vector Bool n) : Bin (ind01 C) := fun t => by
  rw [ind01_get]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [NeZero m] in
lemma ind01_ne_zero (C : Vector Bool n) (t : Fin n) : (ind01 C)[t] ≠ 0 ↔ C[t] = true := by
  rw [ind01_get]; split_ifs with h <;> simp [h]

/-- Safety on a 0/1 vector. -/
lemma one_le_calq_iff {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) {cr : Vector ℚ n}
    (hc : Bin cr) (s : Fin n) (a : Fin m) :
    1 ≤ O.calq cr s a ↔ ∀ δ ∈ M.P s a, supp δ ⊆ {t : Fin n | cr[t] ≠ 0} := by
  rw [← M.one_le_q_iff, ← Rat.cast_le (K := ℝ), Rat.cast_one, O.calq_cast hO]
  have : toR (get cr) = fun t => if t ∈ {t : Fin n | cr[t] ≠ 0} then 1 else 0 := by
    funext t
    rcases hc t with h | h <;> simp only [Fin.getElem_fin] at h <;> simp [h]
  rw [this]
  convert Iff.rfl

omit [NeZero m] in
lemma fl_set_get (fl : Vector (Vector Bool m) n) (s t : Fin n) (a b : Fin m) :
    (fl.set s.val (fl[s].set a.val false a.isLt) s.isLt)[t][b] =
      if s = t ∧ a = b then false else fl[t][b] := by
  rw [vset_get]
  by_cases hst : s = t
  · subst hst; rw [ite_eq_left rfl, vset_get]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  · simp [hst]

/-- Every state removed by `closure` has all actions leaving the set towards a lower stage. -/
theorem closure_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    (aff : Array (List (Fin n × Fin m))) :
    ∀ (f : ℕ) (pend : List (Fin n × Fin m)) (cr : Vector ℚ n) (fl : Vector (Vector Bool m) n)
      (st : Vector ℕ n) (cnt : ℕ) (cr' : Vector ℚ n) (st' : Vector ℕ n) (cnt' : ℕ),
      O.closure aff f pend cr fl st cnt = some (cr', st', cnt') → Bin cr →
      (∀ (s : Fin n) (a : Fin m), cr[s] ≠ 0 → fl[s][a] = false →
        ∃ δ ∈ M.P s a, ∃ t ∈ supp δ, cr[t] = 0) →
      (∀ t : Fin n, cr[t] = 0 → st[t] < cnt) →
      Bin cr' ∧ (∀ s : Fin n, cr[s] = 0 → cr'[s] = 0 ∧ st'[s] = st[s]) ∧
      (∀ s : Fin n, cr[s] ≠ 0 → cr'[s] = 0 → ∀ a : Fin m,
        ∃ δ ∈ M.P s a, ∃ t ∈ supp δ, cr'[t] = 0 ∧ st'[t] < st'[s]) ∧
      (∀ t : Fin n, cr'[t] = 0 → st'[t] < cnt')
  | 0, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [closure] at h
  | f + 1, [], cr, fl, st, cnt, cr', st', cnt', h, hc, _, hst => by
    simp only [closure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨hc, fun _ h => ⟨h, rfl⟩, fun _ h1 h2 => absurd h2 h1, hst⟩
  | f + 1, (s, a) :: rest, cr, fl, st, cnt, cr', st', cnt', h, hc, hfl, hst => by
    simp only [closure] at h
    split_ifs at h with hcond hany
    · -- `(s, a)` is unsafe but `s` keeps another candidate action
      refine closure_spec hO aff f rest cr _ st cnt cr' st' cnt' h hc (fun s' b h1 h2 => ?_) hst
      rw [fl_set_get] at h2
      split_ifs at h2 with hsb
      · obtain ⟨rfl, rfl⟩ := hsb
        have := mt (O.one_le_calq_iff hO hc s a).2 hcond.2.2
        push Not at this
        obtain ⟨δ, hδ, hns⟩ := this
        obtain ⟨t, ht, htc⟩ := Set.not_subset.1 hns
        exact ⟨δ, hδ, t, ht, by simpa using htc⟩
      · exact hfl s' b h1 h2
    · -- `s` has no candidate action left: remove it
      obtain ⟨hcs, -, hq⟩ := hcond
      have hc1 : ∀ t, (cr.set s.val 0 s.isLt)[t] = if s = t then 0 else cr[t] :=
        fun t => vset_get cr s t 0
      have hs1 : ∀ t, (st.set s.val cnt s.isLt)[t] = if s = t then cnt else st[t] :=
        fun t => vset_get st s t cnt
      -- all actions of `s` are unsafe
      have hall : ∀ b : Fin m, ∃ δ ∈ M.P s b, ∃ t ∈ supp δ, cr[t] = 0 := fun b => by
        by_cases hab : a = b
        · subst hab
          have := mt (O.one_le_calq_iff hO hc s a).2 hq
          push Not at this
          obtain ⟨δ, hδ, hns⟩ := this
          obtain ⟨t, ht, htc⟩ := Set.not_subset.1 hns
          exact ⟨δ, hδ, t, ht, by simpa using htc⟩
        · have hfb : (fl.set s.val (fl[s].set a.val false a.isLt) s.isLt)[s][b] = false := by
            simp only [List.any_eq_true, List.mem_finRange, true_and, not_exists,
              Bool.not_eq_true] at hany
            exact hany b
          rw [fl_set_get, ite_eq_right (by rintro ⟨-, h⟩; exact hab h)] at hfb
          exact hfl s b hcs hfb
      have hbin1 : Bin (cr.set s.val 0 s.isLt) := fun t => by
        rw [hc1]; split_ifs
        · exact Or.inl rfl
        · exact hc t
      obtain ⟨hbin', hpres, hrem, hlast⟩ := closure_spec hO aff f _ _ _ _ _ cr' st' cnt' h hbin1
        (fun s' b h1 h2 => by
          have hss : s ≠ s' := by rintro rfl; rw [hc1, ite_eq_left rfl] at h1; exact h1 rfl
          rw [hc1, ite_eq_right hss] at h1
          rw [fl_set_get] at h2
          split_ifs at h2 with hsb
          · exact absurd hsb.1 hss
          · obtain ⟨δ, hδ, t, ht, htc⟩ := hfl s' b h1 h2
            refine ⟨δ, hδ, t, ht, ?_⟩
            rw [hc1]; split_ifs
            · rfl
            · exact htc)
        (fun t ht => by
          rw [hs1]
          by_cases hst' : s = t
          · rw [ite_eq_left hst']; omega
          · rw [ite_eq_right hst']; rw [hc1, ite_eq_right hst'] at ht; have := hst t ht; omega)
      refine ⟨hbin', fun t ht => ?_, fun t h1 h2 => ?_, hlast⟩
      · have hst' : s ≠ t := by rintro rfl; exact hcs ht
        obtain ⟨e1, e2⟩ := hpres t (by rw [hc1, ite_eq_right hst']; exact ht)
        rw [e2, hs1, ite_eq_right hst']
        exact ⟨e1, rfl⟩
      · by_cases hst' : s = t
        · subst hst'
          intro b
          obtain ⟨δ, hδ, u, hu, hcu⟩ := hall b
          have hsu : s ≠ u := by rintro rfl; exact hcs hcu
          obtain ⟨e1, e2⟩ := hpres u (by rw [hc1, ite_eq_right hsu]; exact hcu)
          obtain ⟨-, e4⟩ := hpres s (by rw [hc1, ite_eq_left rfl])
          refine ⟨δ, hδ, u, hu, e1, ?_⟩
          rw [e2, e4, hs1, hs1, ite_eq_right hsu, ite_eq_left rfl]
          exact hst u hcu
        · exact hrem t (by rw [hc1, ite_eq_right hst']; exact h1) h2
    · exact closure_spec hO aff f rest cr fl st cnt cr' st' cnt' h hc hfl hst

/-- The closure's fuel suffices. -/
theorem closure_isSome (aff : Array (List (Fin n × Fin m))) :
    ∀ (f : ℕ) (pend : List (Fin n × Fin m)) (cr : Vector ℚ n) (fl : Vector (Vector Bool m) n)
      (st : Vector ℕ n) (cnt : ℕ),
      pend.length + ∑ t, (if cr[t] ≠ 0 then affLen aff t else 0) < f →
      (O.closure aff f pend cr fl st cnt).isSome
  | 0, _, _, _, _, _, h => by omega
  | f + 1, [], _, _, _, _, _ => by simp [closure]
  | f + 1, (s, a) :: rest, cr, fl, st, cnt, h => by
    simp only [closure]
    split_ifs with hcond hany
    · apply closure_isSome; simp only [List.length_cons] at h; omega
    · apply closure_isSome
      have hc1 : ∀ t, (cr.set s.val 0 s.isLt)[t] = if s = t then 0 else cr[t] :=
        fun t => vset_get cr s t 0
      have hlen := List.length_filter_le (fun p => decide ((cr.set s.val 0 s.isLt)[p.1] ≠ 0 ∧
        (fl.set s.val (fl[s].set a.val false a.isLt) s.isLt)[p.1][p.2] = true))
        ((aff[s.val]?).getD [])
      have hsum : (∑ t, if (cr.set s.val 0 s.isLt)[t] ≠ 0 then affLen aff t else 0) +
          affLen aff s = ∑ t, (if cr[t] ≠ 0 then affLen aff t else 0) := by
        rw [← Finset.sum_erase_add _ _ (mem_univ s), ← Finset.sum_erase_add _ _ (mem_univ s)]
        rw [hc1 s, ite_eq_left rfl, ite_eq_right (by simp), ite_eq_left hcond.1, add_zero]
        congr 1
        exact sum_congr rfl fun t ht => by rw [hc1, ite_eq_right (Ne.symm (ne_of_mem_erase ht))]
      simp only [List.length_append, List.length_cons] at h ⊢
      have hL : affLen aff s = ((aff[s.val]?).getD []).length := rfl
      omega
    · apply closure_isSome; simp only [List.length_cons] at h; omega

theorem finLoop_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) :
    ∀ (f : ℕ) (C : Vector Bool n) (stage : Vector ℕ n) (k : ℕ),
      (univ.filter fun s : Fin n => C[s] = true).card < f →
      (∀ t : Fin n, C[t] = false → stage[t] < k) →
      (∀ s : Fin n, C[s] = false → ∀ a : Fin m,
        (M.r s = 0 ∧ ∃ δ ∈ M.P s a, ∀ t ∈ supp δ, C[t] = false ∧ stage[t] ≤ stage[s]) ∨
        (∃ δ ∈ M.P s a, ∃ t ∈ supp δ, C[t] = false ∧ stage[t] < stage[s])) →
      ∃ (Cf : Vector Bool n) (stf rk : Vector ℕ n),
        O.finLoop aff O.posStates f C stage k = some (Cf, stf, rk) ∧
        (((∀ s : Fin n, Cf[s] = false) ∧ M.FinCert fun s => stf[s]) ∨
          ((∃ s : Fin n, Cf[s] = true) ∧
            M.InfCert {s | Cf[s] = true} fun s => rk[s]))
  | 0, _, _, _, hcard, _, _ => absurd hcard (Nat.not_lt_zero _)
  | f + 1, C, stage, k, hcard, h1, h2 => by
    rw [finLoop]
    simp only
    set safe := O.safeTab C with hsafe_def
    set c0 := attrInit O.posStates C with hc0_def
    have hsome := O.attract_isSome (aff := aff) safe
      ((attrPend O.posStates C safe).length + affSize aff + 1) (attrPend O.posStates C safe) c0
      (Vector.replicate n 0) 1 (by
        have : ∑ t, (if c0[t] = 0 then affLen aff t else 0) ≤ affSize aff := by
          rw [affSize_eq]; exact sum_le_sum fun t _ => by split_ifs <;> simp
        omega)
    obtain ⟨⟨cv, rk⟩, hatt⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hbin, hpres, hend, hwit⟩ := O.attract_spec hO hloc safe _ _ _ _ _ cv rk hatt
      (bin_attrInit _ _) (fun t => by simp)
      (fun s a h0 hs _ => mem_attrPend _ _ _ s a h0 hs)
    rw [hatt]
    simp only
    have hsafe : ∀ (s : Fin n) (a : Fin m),
        safe[s][a] = true ↔ ∀ δ ∈ M.P s a, supp δ ⊆ {u : Fin n | C[u] = true} :=
      fun s a => O.safeTab_iff hO C s a
    have hpos : ∀ s : Fin n, O.posStates[s] = true ↔ 0 < M.r s := O.posStates_iff hO
    have hz : ∀ t : Fin n, cv[t] = 0 → C[t] = true ∧ O.posStates[t] = false := fun t ht => by
      by_contra hc
      have h0 : c0[t] ≠ 0 := by rw [hc0_def, attrInit_get, ite_eq_right hc]; exact one_ne_zero
      exact h0 ((hpres t h0).1 ▸ ht)
    set C1 := Vector.ofFn fun s : Fin n => C[s] && decide (cv[s] ≠ 0) &&
      (List.finRange m).any fun a => safe[s][a] with hC1_def
    have hC1 : ∀ s : Fin n, C1[s] = true ↔ C[s] = true ∧ cv[s] ≠ 0 ∧ ∃ a : Fin m,
        safe[s][a] = true := fun s => by
      simp [hC1_def, Fin.getElem_fin, and_assoc]
    have hC1sub : ∀ s : Fin n, C1[s] = true → C[s] = true := fun s h => ((hC1 s).1 h).1
    set st1 := Vector.ofFn fun s : Fin n => if (C[s] && !C1[s]) = true then k else stage[s]
      with hst1_def
    have hst1 : ∀ t : Fin n, st1[t] = if C[t] = true ∧ C1[t] = false then k else stage[t] :=
      fun t => by simp [hst1_def, Fin.getElem_fin]
    -- the closure
    set pend1 := (List.finRange n).flatMap fun t =>
      if (C[t] && !C1[t]) = true then
        ((aff[t.val]?).getD []).filter fun p => C1[p.1] && safe[p.1][p.2]
      else [] with hpend1
    have hsome2 := O.closure_isSome aff (pend1.length + affSize aff + 1) pend1 (ind01 C1) safe
      st1 (k + 1) (by
        have : ∑ t, (if (ind01 C1)[t] ≠ 0 then affLen aff t else 0) ≤ affSize aff := by
          rw [affSize_eq]; exact sum_le_sum fun t _ => by split_ifs <;> simp
        omega)
    obtain ⟨⟨cr, st2, k2⟩, hcl⟩ := Option.isSome_iff_exists.1 hsome2
    obtain ⟨hbin2, hpres2, hrem2, hlast2⟩ := O.closure_spec hO aff _ _ _ _ _ _ cr st2 k2 hcl
      (bin_ind01 C1)
      (fun s a h1' h2' => by
        rw [ind01_ne_zero] at h1'
        have := mt (hsafe s a).2 (by rw [h2']; exact Bool.false_ne_true)
        push Not at this
        obtain ⟨δ, hδ, hns⟩ := this
        obtain ⟨t, ht, htC⟩ := Set.not_subset.1 hns
        refine ⟨δ, hδ, t, ht, ?_⟩
        rw [ind01_get, ite_eq_right]; intro h; exact htC (hC1sub t h))
      (fun t ht => by
        have hC1t : C1[t] = false := by
          rw [ind01_get] at ht
          split_ifs at ht with h
          · exact absurd ht one_ne_zero
          · simpa using h
        rw [hst1]
        by_cases hCt : C[t] = true
        · rw [ite_eq_left ⟨hCt, hC1t⟩]; omega
        · rw [ite_eq_right (fun h => hCt h.1)]; have := h1 t (by simpa using hCt); omega)
    rw [hcl]
    simp only
    have hC' : ∀ s : Fin n, (Vector.ofFn fun s : Fin n => decide (cr[s] ≠ 0))[s] = true ↔
        cr[s] ≠ 0 := fun s => by simp [Fin.getElem_fin]
    -- membership chain `C' ⊆ C1 ⊆ C`
    have hcrC1 : ∀ s : Fin n, cr[s] ≠ 0 → C1[s] = true := fun s h => by
      by_contra h'
      have : (ind01 C1)[s] = 0 := by rw [ind01_get, ite_eq_right h']
      exact h (hpres2 s this).1
    split_ifs with heq
    · refine ⟨C, stage, rk, rfl, ?_⟩
      by_cases hall : ∀ s : Fin n, C[s] = false
      · left
        refine ⟨hall, fun s a => ?_⟩
        rcases h2 s (hall s) a with ⟨hr, δ, hδ, ht⟩ | ⟨δ, hδ, t, ht, -, hlt⟩
        · exact Or.inl ⟨hr, δ, hδ, fun t h => (ht t h).2⟩
        · exact Or.inr ⟨δ, hδ, t, ht, hlt⟩
      · right
        push Not at hall
        obtain ⟨s0, hs0⟩ := hall
        refine ⟨⟨s0, by simpa using hs0⟩, fun s hs => ?_⟩
        have hs : C[s] = true := hs
        have hcr : cr[s] ≠ 0 := (hC' s).1 (by rw [heq]; exact hs)
        obtain ⟨-, hcv, a, hsa⟩ := (hC1 s).1 (hcrC1 s hcr)
        by_cases hp : O.posStates[s] = true
        · have h0 : c0[s] ≠ 0 := by
            rw [hc0_def, attrInit_get, ite_eq_right (by rintro ⟨-, h⟩; simp [h] at hp)]
            exact one_ne_zero
          refine ⟨a, (hsafe s a).1 hsa, Or.inl ⟨?_, (hpos s).1 hp⟩⟩
          simp only
          rw [(hpres s h0).2]; simp
        · have h0 : c0[s] = 0 := by
            rw [hc0_def, attrInit_get, ite_eq_left ⟨hs, by simpa using hp⟩]
          obtain ⟨a', hsa', hhit⟩ := hwit s h0 hcv
          refine ⟨a', (hsafe s a').1 hsa', Or.inr fun δ hδ => ?_⟩
          obtain ⟨t, ht, -, hlt⟩ := hhit δ hδ
          exact ⟨t, ht, (hsafe s a').1 hsa' δ hδ ht, hlt⟩
    · set C' := Vector.ofFn fun s : Fin n => decide (cr[s] ≠ 0) with hC'_def
      have hsub : ∀ s : Fin n, C'[s] = true → C[s] = true :=
        fun s h => hC1sub s (hcrC1 s ((hC' s).1 h))
      have hC'f : ∀ s : Fin n, C'[s] = false ↔ cr[s] = 0 := fun s => by
        have := hC' s
        constructor
        · intro h; by_contra h'; rw [this.2 h'] at h; exact absurd h (by decide)
        · intro h; cases h' : C'[s]
          · rfl
          · exact absurd h ((hC' s).1 h')
      have hfalse : ∀ s : Fin n, C[s] = false → C'[s] = false := fun s h => by
        cases h' : C'[s]
        · rfl
        · have := hsub s h'; rw [h] at this; exact absurd this (by decide)
      -- states outside `C1` keep their stage from `st1`
      have hout : ∀ t : Fin n, C1[t] = false → cr[t] = 0 ∧ st2[t] = st1[t] := fun t h =>
        hpres2 t (by rw [ind01_get, ite_eq_right (by simp [h])])
      refine finLoop_spec hO hloc f C' st2 k2 ?_ ?_ ?_
      · have hne : ∃ s : Fin n, C[s] = true ∧ C'[s] = false := by
          by_contra hno
          push Not at hno
          apply heq
          ext i hi
          cases hc : C[i] <;> cases hc' : C'[i]
          · rfl
          · have := hsub ⟨i, hi⟩ (by simpa using hc')
            simp only [Fin.getElem_fin] at this; rw [hc] at this; exact absurd this (by decide)
          · exact absurd (hno ⟨i, hi⟩ (by simpa using hc)) (by simp [hc'])
          · rfl
        obtain ⟨s, hs, hs'⟩ := hne
        have hlt : (univ.filter fun s : Fin n => C'[s] = true) ⊂
            (univ.filter fun s : Fin n => C[s] = true) := by
          refine ⟨fun t ht => ?_, fun h => ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at ht ⊢; exact hsub t ht
          · have := h (mem_filter.2 ⟨mem_univ _, hs⟩)
            have h' := (mem_filter.1 this).2
            rw [hs'] at h'; exact absurd h' (by decide)
        have := card_lt_card hlt
        omega
      · intro t ht
        exact hlast2 t ((hC'f t).1 ht)
      · intro s hs a
        have hcrs : cr[s] = 0 := (hC'f s).1 hs
        by_cases hC1s : C1[s] = true
        · -- removed by the closure
          obtain ⟨δ, hδ, t, ht, hct, hlt⟩ :=
            hrem2 s (by rw [ind01_ne_zero]; exact hC1s) hcrs a
          exact Or.inr ⟨δ, hδ, t, ht, (hC'f t).2 hct, hlt⟩
        · have hC1s' : C1[s] = false := by simpa using hC1s
          obtain ⟨-, hst2s⟩ := hout s hC1s'
          rw [hst2s, hst1 s]
          by_cases hCs : C[s] = false
          · -- removed in an earlier round
            rw [ite_eq_right (by simp [hCs])]
            have hstage : ∀ t : Fin n, C[t] = false → C'[t] = false ∧ st2[t] = stage[t] :=
              fun t ht => by
                have hC1t : C1[t] = false := by
                  cases h' : C1[t]
                  · rfl
                  · have := hC1sub t h'; rw [ht] at this; exact absurd this (by decide)
                obtain ⟨-, e⟩ := hout t hC1t
                refine ⟨hfalse t ht, ?_⟩
                rw [e, hst1, ite_eq_right (by simp [ht])]
            rcases h2 s hCs a with ⟨hr, δ, hδ, ht⟩ | ⟨δ, hδ, t, ht, htC, hlt⟩
            · refine Or.inl ⟨hr, δ, hδ, fun t htt => ?_⟩
              obtain ⟨e1, e2⟩ := ht t htt
              obtain ⟨e3, e4⟩ := hstage t e1
              exact ⟨e3, by rw [e4]; exact e2⟩
            · obtain ⟨e3, e4⟩ := hstage t htC
              exact Or.inr ⟨δ, hδ, t, ht, e3, by rw [e4]; exact hlt⟩
          · -- removed by the attractor step, stage `k`
            have hCs' : C[s] = true := by simpa using hCs
            rw [ite_eq_left ⟨hCs', hC1s'⟩]
            by_cases hsa : safe[s][a] = true
            · have hcv : cv[s] = 0 := by
                by_contra hcv
                have := (hC1 s).2 ⟨hCs', hcv, a, hsa⟩
                rw [hC1s'] at this; exact absurd this (by decide)
              obtain ⟨-, hps⟩ := hz s hcv
              have hr : M.r s = 0 :=
                le_antisymm (not_lt.1 fun h => by simp [(hpos s).2 h] at hps) (M.r_nonneg s)
              obtain ⟨δ, hδ, hδz⟩ := O.exists_supp_of_calq_nonpos hO hbin (hend s a hcv hsa)
              refine Or.inl ⟨hr, δ, hδ, fun t ht => ?_⟩
              have htz := hδz t ht
              have hCt := (hz t htz).1
              have hC1t : C1[t] = false := by
                cases h' : C1[t]
                · rfl
                · exact absurd htz ((hC1 t).1 h').2.1
              obtain ⟨e1, e2⟩ := hout t hC1t
              refine ⟨(hC'f t).2 e1, ?_⟩
              rw [e2, hst1, ite_eq_left ⟨hCt, hC1t⟩]
            · have := mt (hsafe s a).2 hsa
              push Not at this
              obtain ⟨δ, hδ, hns⟩ := this
              obtain ⟨t, ht, htC⟩ := Set.not_subset.1 hns
              have hCt : C[t] = false := by simpa using htC
              have hC1t : C1[t] = false := by
                cases h' : C1[t]
                · rfl
                · have := hC1sub t h'; rw [hCt] at this; exact absurd this (by decide)
              obtain ⟨e1, e2⟩ := hout t hC1t
              refine Or.inr ⟨δ, hδ, t, ht, (hC'f t).2 e1, ?_⟩
              rw [e2, hst1, ite_eq_right (by simp [hCt])]
              exact h1 t hCt

/-- **The finiteness check is correct and always answers.** -/
theorem finCheck_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) :
    ∃ b, O.finCheck aff = some b ∧ (b = true ↔ M.FiniteValue) := by
  obtain ⟨Cf, stf, rk, hrun, hres⟩ := O.finLoop_spec hO hloc (n + 1) (Vector.replicate n true)
    (Vector.replicate n 0) 0
    (by have := card_le_univ (univ.filter fun s : Fin n => (Vector.replicate n true)[s] = true)
        simp only [Fintype.card_fin] at this; omega)
    (fun t ht => by simp at ht) (fun s hs => by simp at hs)
  refine ⟨Cf.all (· == false), by simp [finCheck, finRun, hrun], ?_⟩
  rcases hres with ⟨hall, hcert⟩ | ⟨⟨s, hs⟩, hcert⟩
  · have : Cf.all (· == false) = true := by
      rw [Vector.all_eq_true]; intro i hi; simpa using hall ⟨i, hi⟩
    simp only [this, true_iff]
    exact M.finiteValue_of_finCert hcert
  · have : Cf.all (· == false) = false := by
      rw [Bool.eq_false_iff, ne_eq, Vector.all_eq_true]
      intro h; have := h s s.isLt; simp_all
    simp only [this, Bool.false_eq_true, false_iff]
    exact M.not_finiteValue_of_infCert hcert ⟨s, hs⟩

end Oracle

namespace SparseData

variable [NeZero m] (D : SparseData n m)

/-- **The finiteness check on checked sparse data.** It always answers, and answers `true`
exactly when the value is finite. -/
theorem finCheck_spec (hv : D.valid = true) :
    ∃ b, D.oracle.finCheck D.aff = some b ∧
      (b = true ↔ (D.toExec.toRMDP (valid_spec hv)).FiniteValue) :=
  D.oracle.finCheck_spec (correct hv) D.aff_local

/-- If the check says finite, ERVI terminates for every `ε > 0`. -/
theorem ervi_terminates_of_finCheck (hv : D.valid = true)
    (hfin : D.oracle.finCheck D.aff = some true) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.ervi ε fuel).isSome := by
  obtain ⟨b, hb, hiff⟩ := D.finCheck_spec hv
  rw [hfin, Option.some.injEq] at hb
  exact D.ervi_terminates_of_valid hv (hiff.1 hb.symm) hε

end SparseData

end RobustVI.Impl
