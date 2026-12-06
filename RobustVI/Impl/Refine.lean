import RobustVI.Exec.Instances
import RobustVI.Impl.Core

/-!
# The fast implementation refines the verified specification

Each function of `RobustVI.Impl` (core Lean only, compiled natively by `lake exe ervi`) agrees
with its specification in `RobustVI.Exec`, which is stated with functions and `Finset`s and
verified against the paper's operators. Hence:

* `Oracle.ervi_sound`, `Oracle.ervi_terminates`: soundness and termination of the fast ERVI for any
  oracle whose specification is correct;
* `IntervalData.ervi_sound`, `LinfData.ervi_sound`, `L1Data.ervi_sound` and the matching
  `ervi_terminates`: the same for the three concrete oracles, with no assumption on the oracle.
-/

open Finset

namespace RobustVI.Impl

open Exec

variable {n m : ℕ}

/-! ### Vectors and folds -/

/-- A vector as a function. -/
def get (v : Vector ℚ n) : Fin n → ℚ := fun i => v[i]

@[simp] lemma get_apply (v : Vector ℚ n) (i : Fin n) : get v i = v[i] := rfl

@[simp] lemma get_ofFn (f : Fin n → ℚ) : get (Vector.ofFn f) = f := by funext i; simp [get]

@[simp] lemma ofFn_get (v : Vector ℚ n) : Vector.ofFn (get v) = v := by ext i hi; simp [get]

lemma vsum_eq (f : Fin n → ℚ) : vsum n f = ∑ i, f i := by
  rw [vsum, Fin.foldl_eq_foldl_finRange, Fin.sum_univ_def]
  suffices ∀ (l : List (Fin n)) (c : ℚ), l.foldl (fun acc i => acc + f i) c = c + (l.map f).sum by
    simpa using this _ 0
  intro l
  induction l with
  | nil => simp
  | cons a l ih => intro c; simp [ih, add_assoc]

lemma foldl_max (f : Fin m → ℚ) :
    ∀ (l : List (Fin m)) (c : ℚ), c ≤ l.foldl (fun acc a => max acc (f a)) c ∧
      (∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) c) ∧
      (l.foldl (fun acc a => max acc (f a)) c = c ∨
        ∃ a ∈ l, l.foldl (fun acc a => max acc (f a)) c = f a)
  | [], c => by simp
  | a :: l, c => by
    obtain ⟨h1, h2, h3⟩ := foldl_max f l (max c (f a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨(le_max_left _ _).trans h1, ⟨(le_max_right _ _).trans h1, h2⟩, ?_⟩
    rcases h3 with h | ⟨b, hb, h⟩
    · rcases max_choice c (f a) with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr ⟨b, hb, h⟩)

lemma vmax_eq [NeZero m] (f : Fin m → ℚ) : vmax f = RatOracle.maxQ f := by
  rw [vmax, Fin.foldl_eq_foldl_finRange, RatOracle.maxQ]
  obtain ⟨h1, h2, h3⟩ := foldl_max f (List.finRange m) (f 0)
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun a _ => h2 a (List.mem_finRange a))
  rcases h3 with h | ⟨a, -, h⟩ <;> rw [h] <;> exact Finset.le_sup' f (mem_univ _)

/-- Two strictly decreasing lists with the same members are equal. -/
lemma eq_of_pairwise_gt : ∀ {l₁ l₂ : List ℚ}, l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ l₂ := by
        have := (h a).1 (by simp); simp only [List.mem_cons] at this; tauto
      have hb : b ∈ l₁ := by
        have := (h b).2 (by simp); simp only [List.mem_cons] at this
        rcases this with h' | h'
        · exact absurd h'.symm hne
        · exact h'
      exact lt_asymm (h₂.1 a ha) (h₁.1 b hb)
    subst hab
    refine congrArg _ (eq_of_pairwise_gt h₁.2 h₂.2 fun x => ?_)
    constructor
    · intro hx
      have := (h x).1 (by simp [hx]); simp only [List.mem_cons] at this
      exact this.resolve_left (ne_of_lt (h₁.1 x hx))
    · intro hx
      have := (h x).2 (by simp [hx]); simp only [List.mem_cons] at this
      exact this.resolve_left (ne_of_lt (h₂.1 x hx))

/-! ### The oracle interface -/

namespace Oracle

variable [NeZero m] (O : Oracle n m)

/-- The specification of an oracle, as a `RatOracle`. -/
def spec : RatOracle n m := ⟨get O.rq, fun x s a => O.calq (Vector.ofFn x) s a⟩

omit [NeZero m] in
@[simp] lemma spec_rq (s : Fin n) : O.spec.rq s = O.rq[s] := rfl

omit [NeZero m] in
@[simp] lemma spec_calq (x : Vector ℚ n) : O.spec.calq (get x) = O.calq x := by
  funext s a; simp [spec]

omit [NeZero m] in
@[simp] lemma table_get (x : Vector ℚ n) (s : Fin n) (a : Fin m) :
    (O.table x)[s][a] = O.calq x s a := by simp [table]

lemma bellman_eq (x : Vector ℚ n) : get (O.bellman x) = O.spec.BQ (get x) := by
  funext s; simp [bellman, table, RatOracle.BQ, vmax_eq, memo_eq]

/-! ### Algorithm 1 -/

/-- The set of states marked in `T`. -/
def tset (T : Vector Bool n) : Finset (Fin n) := univ.filter fun s => T[s] = true

lemma indic_eq (T : Vector Bool n) :
    Oracle.indic T = Vector.ofFn (RatOracle.indicQ (tset T)) := by
  ext i hi; simp [indic, RatOracle.indicQ, tset]

variable (q : Table n m)

/-- The table as a function. -/
def qf : Fin n → Fin m → ℚ := fun s a => q[s][a]

omit [NeZero m] in
lemma esc_eq (lam : ℚ) (T : Vector Bool n) (s : Fin n) :
    O.esc q lam (indic T) s = O.spec.escB (qf q) lam (tset T) s := by
  rw [esc, RatOracle.escB, indic_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  rfl

omit [NeZero m] in
lemma sweep_eq (lam : ℚ) :
    ∀ (k : ℕ) (T : Vector Bool n) (v : Vector ℚ n), (tset T).card ≤ k →
      get (O.sweep q lam k T v) = O.spec.sweepQ (qf q) lam (tset T) (get v)
  | 0, T, v, hk => by
    have hT : tset T = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    rw [sweep, RatOracle.sweepQ, hT, dite_eq_right (by simp)]
  | k + 1, T, v, hk => by
    rw [sweep]
    set p : Fin n → Bool := fun s => T[s] && O.esc q lam (indic T) s
    have hp : ∀ s, p s = true ↔ s ∈ (tset T).filter fun s => O.spec.escB (qf q) lam (tset T) s :=
      fun s => by simp [p, tset, esc_eq]
    rcases hf : (List.finRange n).find? p with _ | s
    · simp only [p] at hf; simp only [hf]
      rw [RatOracle.sweepQ, dite_eq_right]
      rintro ⟨s, hs⟩
      exact List.find?_eq_none.1 hf s (List.mem_finRange s) ((hp s).2 hs)
    · obtain ⟨hps, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.1 hf
      have hne : ((tset T).filter fun s => O.spec.escB (qf q) lam (tset T) s).Nonempty :=
        ⟨s, (hp s).1 hps⟩
      have hmin : ((tset T).filter fun s => O.spec.escB (qf q) lam (tset T) s).min' hne = s := by
        refine le_antisymm (min'_le _ _ ((hp s).1 hps)) (le_min' _ _ _ fun t ht => ?_)
        by_contra hlt
        push Not at hlt
        have hpw := List.pairwise_lt_finRange n
        rw [hl, List.pairwise_append] at hpw
        have ht' : t ∈ as ++ s :: bs := hl ▸ List.mem_finRange t
        rcases List.mem_append.1 ht' with h | h
        · simpa [(hp t).2 ht] using has t h
        · rcases List.mem_cons.1 h with h | h
          · exact absurd h (ne_of_lt hlt)
          · exact absurd (List.pairwise_cons.1 hpw.2.1).1 (fun h' => absurd (h' t h) (not_lt.2 hlt.le))
      simp only [p] at hf; simp only [hf]
      rw [RatOracle.sweepQ, dite_eq_left hne, hmin]
      have hT : tset (T.set s false) = (tset T).erase s := by
        ext t
        simp only [tset, mem_filter, mem_univ, true_and, mem_erase, Fin.getElem_fin,
          Vector.getElem_set]
        by_cases h : t = s
        · subst h; simp
        · have : (s : ℕ) ≠ t := fun e => h (Fin.ext e.symm)
          simp [h, this]
      have hv : get (v.set s lam) = Function.update (get v) s lam := by
        funext t
        simp only [get_apply, Fin.getElem_fin, Vector.getElem_set, Function.update]
        by_cases h : t = s
        · subst h; simp
        · have : (s : ℕ) ≠ t := fun e => h (Fin.ext e.symm)
          simp [h, this]
      have hmem : s ∈ tset T := (mem_filter.1 ((hp s).1 hps)).1
      rw [← hT, ← hv]
      refine sweep_eq lam k _ _ ?_
      rw [hT, card_erase_of_mem hmem]; omega

lemma init_eq : get (O.init q) = O.spec.initQ (qf q) := by
  funext s; simp [init, RatOracle.initQ, vmax_eq]; rfl

omit [NeZero m] in
lemma round_eq (v : Vector ℚ n) (lam : ℚ) :
    get (O.round q v lam) = O.spec.roundQ (qf q) (get v) lam := by
  rw [round, sweep_eq]
  · congr 1; ext s
    rw [tset, mem_filter, mem_filter]
    simp
  · exact (card_le_univ _).trans (by simp)

lemma mem_insertDesc (x y : ℚ) : ∀ l : List ℚ, y ∈ insertDesc x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertDesc]
  | z :: l => by
    rw [insertDesc]; split_ifs with h1 h2
    · simp
    · subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, mem_insertDesc x y l]; tauto

lemma pairwise_insertDesc (x : ℚ) : ∀ l : List ℚ, l.Pairwise (· > ·) →
    (insertDesc x l).Pairwise (· > ·)
  | [] => by simp [insertDesc]
  | z :: l => by
    intro hl
    rw [insertDesc]; split_ifs with h1 h2
    · refine List.Pairwise.cons (fun b hb => ?_) hl
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact ((List.pairwise_cons.1 hl).1 b hb).trans h1
    · exact hl
    · have hzx : x < z := lt_of_le_of_ne (not_lt.1 h1) h2
      refine List.Pairwise.cons (fun b hb => ?_)
        (pairwise_insertDesc x l (List.pairwise_cons.1 hl).2)
      rcases (mem_insertDesc x b l).1 hb with rfl | hb
      · exact hzx
      · exact (List.pairwise_cons.1 hl).1 b hb

lemma foldr_insert {α : Type*} (g : α → ℚ) :
    ∀ (l : List α) (acc : List ℚ), acc.Pairwise (· > ·) →
      (l.foldr (fun a acc => insertDesc (g a) acc) acc).Pairwise (· > ·) ∧
      ∀ x, x ∈ l.foldr (fun a acc => insertDesc (g a) acc) acc ↔ (∃ a ∈ l, g a = x) ∨ x ∈ acc
  | [], acc, h => by simpa using h
  | a :: l, acc, h => by
    obtain ⟨h1, h2⟩ := foldr_insert g l acc h
    refine ⟨pairwise_insertDesc _ _ h1, fun x => ?_⟩
    simp only [List.foldr_cons, mem_insertDesc, h2, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

omit [NeZero m] in
lemma thresholds_spec : (O.thresholds q).Pairwise (· > ·) ∧
    ∀ x, x ∈ O.thresholds q ↔ ∃ (s : Fin n) (a : Fin m), O.rq[s] = 0 ∧ q[s][a] = x := by
  suffices ∀ (l : List (Fin n)), (l.foldr (fun (s : Fin n) acc => if O.rq[s] = 0 then
      (List.finRange m).foldr (fun (a : Fin m) acc => insertDesc q[s][a] acc) acc else acc)
        []).Pairwise (· > ·) ∧ ∀ x, x ∈ l.foldr (fun (s : Fin n) acc => if O.rq[s] = 0 then
      (List.finRange m).foldr (fun (a : Fin m) acc => insertDesc q[s][a] acc) acc else acc) [] ↔
        ∃ s ∈ l, ∃ a : Fin m, O.rq[s] = 0 ∧ q[s][a] = x by
    obtain ⟨h1, h2⟩ := this (List.finRange n)
    exact ⟨h1, fun x => by rw [thresholds, h2 x]; simp⟩
  intro l
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.foldr_cons]
    split_ifs with hs
    · obtain ⟨h1, h2⟩ := foldr_insert (fun a : Fin m => q[s][a]) (List.finRange m) _ ih.1
      refine ⟨h1, fun x => ?_⟩
      rw [h2, ih.2]; simp only [Fin.getElem_fin] at hs; simp [hs]
    · refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2]; simp only [Fin.getElem_fin] at hs; simp [hs]

omit [NeZero m] in
lemma thresholds_eq : O.thresholds q = O.spec.threshQ (qf q) := by
  obtain ⟨h1, h2⟩ := O.thresholds_spec q
  refine eq_of_pairwise_gt h1 ?_ fun x => ?_
  · rw [RatOracle.threshQ, List.pairwise_reverse]
    exact (sortedLT_sort _).pairwise
  · rw [h2, RatOracle.threshQ, List.mem_reverse, mem_sort, RatOracle.QsetQ, mem_image]
    constructor
    · rintro ⟨s, a, hs, rfl⟩; exact ⟨(s, a), mem_filter.2 ⟨mem_univ _, hs⟩, rfl⟩
    · rintro ⟨⟨s, a⟩, hp, rfl⟩; exact ⟨s, a, (mem_filter.1 hp).2, rfl⟩

omit [NeZero m] in
lemma foldl_round_eq (l : List ℚ) (v : Vector ℚ n) :
    get (l.foldl (O.round q) v) = l.foldl (O.spec.roundQ (qf q)) (get v) := by
  induction l generalizing v with
  | nil => rfl
  | cons lam l ih => simp only [List.foldl_cons, ih, round_eq]

lemma sound_eq (x : Vector ℚ n) : get (O.sound x) = O.spec.applyQ (get x) := by
  have hq : qf (O.table x) = O.spec.calq (get x) := by funext s a; simp [qf, table]
  simp only [sound, RatOracle.applyQ, memo_eq, memo2_eq]
  rw [foldl_round_eq, init_eq, thresholds_eq, hq]

/-! ### Algorithm 2 -/

lemma inner_eq (δ : ℚ) :
    ∀ (k : ℕ) (L : Vector ℚ n), (O.inner δ k L).map get = O.spec.innerQ δ k (get L)
  | 0, L => rfl
  | k + 1, L => by
    have hB := O.bellman_eq L
    have hiff : (∀ s : Fin n, (O.bellman L)[s] - L[s] ≤ δ) ↔
        ∀ s, O.spec.BQ (get L) s - get L s ≤ δ := by
      simp only [← hB, get_apply]
    simp only [inner, RatOracle.innerQ]
    by_cases h : ∀ s : Fin n, (O.bellman L)[s] - L[s] ≤ δ
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), inner_eq δ k, hB]

lemma forLoop_eq : ∀ (k : ℕ) (U : Vector ℚ n), (O.forLoop k U).map get = O.spec.forQ k (get U)
  | 0, U => rfl
  | k + 1, U => by
    have hA := O.sound_eq U
    have hiff : (∀ s : Fin n, (O.sound U)[s] ≤ U[s]) ↔ ∀ s, O.spec.applyQ (get U) s ≤ get U s := by
      simp only [← hA, get_apply]
    simp only [forLoop, RatOracle.forQ]
    by_cases h : ∀ s : Fin n, (O.sound U)[s] ≤ U[s]
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), forLoop_eq k, memo_eq, ← hA]
      congr 1; funext s; simp

lemma ceil_eq (q : ℚ) : (-(-q).floor).toNat = ⌈q⌉₊ := by
  rw [← Int.ceil_toNat, ← neg_neg ⌈q⌉, ← Int.floor_neg]
  congr 2

lemma rounds_eq (ε : ℚ) (fuel : ℕ) : ∀ (k j : ℕ) (L : Vector ℚ n),
    (O.rounds ε fuel k j L).map (Prod.map get get) = O.spec.roundsQ ε fuel k j (get L)
  | 0, j, L => rfl
  | k + 1, j, L => by
    simp only [rounds, RatOracle.roundsQ]
    have hi := O.inner_eq (epsI ε j) fuel L
    rw [show epsI ε j = RatOracle.epsQ ε j from rfl] at hi ⊢
    rcases h : O.inner (RatOracle.epsQ ε j) fuel L with _ | L'
    · rw [h] at hi; rw [← hi]; rfl
    · rw [h] at hi; rw [← hi]
      simp only [Option.map_some]
      have hf := O.forLoop_eq (-(-(1 / RatOracle.epsQ ε j)).floor).toNat
        (Vector.ofFn fun s => L'[s] + ε)
      rw [ceil_eq] at hf
      rw [ceil_eq, memo_eq, show (fun s => get L' s + ε) = get (Vector.ofFn fun s => L'[s] + ε) by
        simp, ← hf]
      rcases O.forLoop ⌈1 / RatOracle.epsQ ε j⌉₊ (Vector.ofFn fun s => L'[s] + ε) with _ | U
      · simp only [Option.map_none]; exact rounds_eq ε fuel k (j + 1) L'
      · rfl

lemma ervi_eq (ε : ℚ) (fuel : ℕ) :
    (O.ervi ε fuel).map (Prod.map get get) = O.spec.erviQ ε fuel := by
  rw [ervi, rounds_eq, RatOracle.erviQ]
  congr 1; funext s; simp

/-- **Soundness of the fast ERVI.** -/
theorem ervi_sound {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) {ε : ℚ} (hε : 0 < ε)
    {fuel : ℕ} {L U : Vector ℚ n} (h : O.ervi ε fuel = some (L, U)) (hV : M.FiniteValue) :
    toR (get L) ≤ M.V ∧ M.V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  RatOracle.erviQ_sound hO hε (by rw [← ervi_eq, h]; rfl) hV

/-- **Termination of the fast ERVI.** -/
theorem ervi_terminates {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (hV : M.FiniteValue)
    {ε : ℚ} (hε : 0 < ε) : ∃ fuel, (O.ervi ε fuel).isSome := by
  obtain ⟨fuel, h⟩ := RatOracle.erviQ_terminates hO hV hε
  exact ⟨fuel, by rw [← ervi_eq, Option.isSome_map] at h; exact h⟩

end Oracle

/-! ### Box filling and the concrete oracles -/

section Box

variable (l u y : Fin n → ℚ) (c : ℚ)

lemma massLE_eq (t : ℚ) :
    Impl.massLE (Vector.ofFn l) (Vector.ofFn u) (Vector.ofFn y) t = Exec.massLE l u y t := by
  simp [Impl.massLE, Exec.massLE, vsum_eq]

lemma theta_eq :
    Impl.theta (Vector.ofFn l) (Vector.ofFn u) c (Vector.ofFn y) = Exec.theta l u c y := by
  set C := (univ.image y).filter fun t => c ≤ Exec.massLE l u y t
  set Ls := ((List.finRange n).map fun s => (Vector.ofFn y)[s]).filter
    fun t => decide (c ≤ Impl.massLE (Vector.ofFn l) (Vector.ofFn u) (Vector.ofFn y) t)
  have hmem : ∀ t, t ∈ Ls ↔ t ∈ C := fun t => by simp [Ls, C, massLE_eq]
  rw [Impl.theta, Exec.theta]
  change (Ls.min?).getD 0 = _
  by_cases hC : C.Nonempty
  · rw [dite_eq_left hC]
    obtain ⟨t, ht⟩ := hC
    rcases hL : Ls.min? with _ | a
    · exact absurd ((hmem t).2 ht) (by simp [List.min?_eq_none_iff.1 hL])
    · obtain ⟨ha, hle⟩ := List.min?_eq_some_iff.1 hL
      exact le_antisymm (hle _ ((hmem _).2 (min'_mem _ _)))
        (min'_le _ _ ((hmem a).1 ha))
  · rw [dite_eq_right hC]
    have : Ls = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => hC ⟨t, (hmem t).1 ht⟩
    simp [this]

lemma boxFill_eq :
    get (Impl.boxFill (Vector.ofFn l) (Vector.ofFn u) c (Vector.ofFn y)) = Exec.boxFill l u c y := by
  funext s
  simp [Impl.boxFill, Exec.boxFill, theta_eq, vsum_eq]

lemma vmin_eq (x : Fin n → ℚ) : Impl.vmin (Vector.ofFn x) = Exec.vmin x := by
  set Ls := (List.finRange n).map fun s => (Vector.ofFn x)[s]
  have hmem : ∀ t, t ∈ Ls ↔ t ∈ univ.image x := fun t => by simp [Ls]
  rw [Impl.vmin, Exec.vmin]
  change (Ls.min?).getD 0 = _
  by_cases hC : (univ.image x).Nonempty
  · rw [dite_eq_left hC]
    obtain ⟨t, ht⟩ := hC
    rcases hL : Ls.min? with _ | a
    · exact absurd ((hmem t).2 ht) (by simp [List.min?_eq_none_iff.1 hL])
    · obtain ⟨ha, hle⟩ := List.min?_eq_some_iff.1 hL
      exact le_antisymm (hle _ ((hmem _).2 (min'_mem _ _))) (min'_le _ _ ((hmem a).1 ha))
  · rw [dite_eq_right hC]
    have : Ls = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht => hC ⟨t, (hmem t).1 ht⟩
    simp [this]

lemma l1Value_eq (μ : Fin n → ℚ) (ρ : ℚ) (x : Fin n → ℚ) :
    Impl.l1Value (Vector.ofFn μ) ρ (Vector.ofFn x) = Exec.l1Value μ ρ x := by
  have h0 : Vector.replicate n (0 : ℚ) = Vector.ofFn fun _ => 0 := by ext i hi; simp
  have hneg : (Vector.ofFn fun s => -(Vector.ofFn x)[s]) = Vector.ofFn fun s => -x s := by
    ext i hi; simp
  have hb := boxFill_eq (fun _ => (0 : ℚ)) μ (fun s => -x s) (min (ρ / 2) 1)
  have hb' : ∀ t : Fin n, (Impl.boxFill (Vector.ofFn fun _ => (0 : ℚ)) (Vector.ofFn μ)
      (min (ρ / 2) 1) (Vector.ofFn fun s => -x s))[t] =
      Exec.boxFill (fun _ => 0) μ (min (ρ / 2) 1) (fun s => -x s) t := fun t => congrFun hb t
  simp only [Impl.l1Value, Exec.l1Value, h0, hneg, vsum_eq, vmin_eq, hb']
  simp

end Box

namespace IntervalData

/-- The verified-model view of interval data. -/
def toExec (D : IntervalData n m) : Exec.IntervalData n m := ⟨D.r, D.lo, D.hi⟩

lemma oracle_spec [NeZero m] (D : IntervalData n m) : D.oracle.spec = D.toExec.oracle := by
  have hrq : get D.oracle.rq = D.r := get_ofFn _
  unfold Oracle.spec
  congr 1
  funext x s a
  have hb := boxFill_eq (D.lo s a) (D.hi s a) x 1
  have hb' : ∀ t : Fin n, (Impl.boxFill (Vector.ofFn (D.lo s a)) (Vector.ofFn (D.hi s a)) 1
      (Vector.ofFn x))[t] = Exec.boxFill (D.lo s a) (D.hi s a) 1 x t := fun t => congrFun hb t
  simp only [IntervalData.oracle, vsum_eq, Exec.IntervalData.resp, toExec, hb']
  simp

variable [NeZero m] (D : IntervalData n m) (h : D.toExec.Valid)

/-- **The fast interval ERVI is sound.** -/
theorem ervi_sound {ε : ℚ} (hε : 0 < ε) {fuel : ℕ} {L U : Vector ℚ n}
    (hrun : D.oracle.ervi ε fuel = some (L, U)) (hV : (D.toExec.toRMDP h).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP h).V ∧ (D.toExec.toRMDP h).V ≤ toR (get U) ∧
      ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  D.oracle.ervi_sound (D.oracle_spec ▸ Exec.IntervalData.correct h) hε hrun hV

omit [NeZero m] in
/-- The runtime validity check implies validity. -/
theorem valid_spec (hv : D.valid = true) : D.toExec.Valid := by
  simpa [IntervalData.valid, toExec, Exec.IntervalData.Valid, vsum_eq] using hv

/-- **Soundness for checked data.** If `D.valid` holds and ERVI returns `(L, U)`, then
`L ≤ V ≤ U` and `U - L ≤ ε` for the robust MDP described by `D`. -/
theorem ervi_sound_of_valid (hv : D.valid = true) {ε : ℚ} (hε : 0 < ε) {fuel : ℕ}
    {L U : Vector ℚ n} (hrun : D.oracle.ervi ε fuel = some (L, U))
    (hV : (D.toExec.toRMDP (valid_spec D hv)).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP (valid_spec D hv)).V ∧
      (D.toExec.toRMDP (valid_spec D hv)).V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  ervi_sound D (valid_spec D hv) hε hrun hV

/-- **The fast interval ERVI terminates.** -/
theorem ervi_terminates (hV : (D.toExec.toRMDP h).FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.oracle.ervi ε fuel).isSome :=
  D.oracle.ervi_terminates (D.oracle_spec ▸ Exec.IntervalData.correct h) hV hε

end IntervalData

namespace LinfData

/-- The verified-model view of `L∞` data. -/
def toExec (D : LinfData n m) : Exec.LinfData n m := ⟨D.r, D.mu, D.rho⟩

lemma oracle_spec [NeZero m] (D : LinfData n m) : D.oracle.spec = D.toExec.oracle := by
  rw [LinfData.oracle, IntervalData.oracle_spec]
  rfl

variable [NeZero m] (D : LinfData n m) (h : D.toExec.Valid)

/-- **The fast `L∞` ERVI is sound.** -/
theorem ervi_sound {ε : ℚ} (hε : 0 < ε) {fuel : ℕ} {L U : Vector ℚ n}
    (hrun : D.oracle.ervi ε fuel = some (L, U)) (hV : (D.toExec.toRMDP h).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP h).V ∧ (D.toExec.toRMDP h).V ≤ toR (get U) ∧
      ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  D.oracle.ervi_sound (D.oracle_spec ▸ Exec.LinfData.correct h) hε hrun hV

/-- **The fast `L∞` ERVI terminates.** -/
theorem ervi_terminates (hV : (D.toExec.toRMDP h).FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.oracle.ervi ε fuel).isSome :=
  D.oracle.ervi_terminates (D.oracle_spec ▸ Exec.LinfData.correct h) hV hε

end LinfData

namespace L1Data

/-- The verified-model view of `L₁` data. -/
def toExec (D : L1Data n m) : Exec.L1Data n m := ⟨D.r, D.mu, D.rho⟩

lemma oracle_spec [NeZero m] (D : L1Data n m) : D.oracle.spec = D.toExec.oracle := by
  unfold Oracle.spec
  congr 1
  · exact get_ofFn _
  · funext x s a
    simp only [L1Data.oracle, toExec, l1Value_eq]

variable [NeZero m] (D : L1Data n m) (h : D.toExec.Valid)

/-- **The fast `L₁` ERVI is sound.** -/
theorem ervi_sound {ε : ℚ} (hε : 0 < ε) {fuel : ℕ} {L U : Vector ℚ n}
    (hrun : D.oracle.ervi ε fuel = some (L, U)) (hV : (D.toExec.toRMDP h).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP h).V ∧ (D.toExec.toRMDP h).V ≤ toR (get U) ∧
      ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  D.oracle.ervi_sound (D.oracle_spec ▸ Exec.L1Data.correct h) hε hrun hV

/-- **The fast `L₁` ERVI terminates.** -/
theorem ervi_terminates (hV : (D.toExec.toRMDP h).FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.oracle.ervi ε fuel).isSome :=
  D.oracle.ervi_terminates (D.oracle_spec ▸ Exec.L1Data.correct h) hV hε

end L1Data

/-! ### Sparse interval data -/

/-- `∑_t ∑_i [σ i = t] f i = ∑_i f i`. -/
lemma sum_fiber {k : ℕ} {R : Type*} [AddCommMonoid R] (σ : Fin k → Fin n) (f : Fin k → R) :
    ∑ t, ∑ i, (if σ i = t then f i else 0) = ∑ i, f i := by
  rw [Finset.sum_comm]; simp

namespace SparseData

variable (D : SparseData n m)

/-- Lower bound of `δ(t)`: the sum of the lower bounds listed for `t`. -/
def lo (s : Fin n) (a : Fin m) (t : Fin n) : ℚ :=
  ∑ i : Fin (D.supp s a).size, if (D.supp s a)[i].1 = t then (D.supp s a)[i].2.1 else 0

/-- Upper bound of `δ(t)`. -/
def hi (s : Fin n) (a : Fin m) (t : Fin n) : ℚ :=
  ∑ i : Fin (D.supp s a).size, if (D.supp s a)[i].1 = t then (D.supp s a)[i].2.2 else 0

/-- The verified-model view of sparse data. -/
def toExec : Exec.IntervalData n m := ⟨D.r, D.lo, D.hi⟩

variable {D}

/-- The runtime validity check implies validity. -/
theorem valid_spec (hv : D.valid = true) : D.toExec.Valid := by
  simp only [SparseData.valid, vsum_eq, decide_eq_true_eq] at hv
  refine ⟨hv.1, fun s a => ⟨fun t => ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [toExec, lo]
    exact sum_nonneg fun i _ => by split_ifs; exacts [((hv.2 s a).1 i).1, le_rfl]
  · simp only [toExec, lo, hi]
    exact sum_le_sum fun i _ => by split_ifs; exacts [((hv.2 s a).1 i).2, le_rfl]
  · simp only [toExec, lo]; rw [sum_fiber]; exact (hv.2 s a).2.1
  · simp only [toExec, hi]; rw [sum_fiber]; exact (hv.2 s a).2.2

/-- **The sparse interval oracle is correct.** -/
theorem correct [NeZero m] (hv : D.valid = true) :
    D.oracle.spec.Correct (D.toExec.toRMDP (valid_spec hv)) := by
  have hv' := hv
  simp only [SparseData.valid, vsum_eq, decide_eq_true_eq] at hv'
  refine ⟨fun s => by simp [Oracle.spec, SparseData.oracle, Exec.IntervalData.toRMDP, toExec],
    fun x s a => ?_⟩
  set tr := D.supp s a
  set k := tr.size
  set lk : Fin k → ℚ := fun i => tr[i].2.1
  set uk : Fin k → ℚ := fun i => tr[i].2.2
  set yk : Fin k → ℚ := fun i => x tr[i].1
  set σ : Fin k → Fin n := fun i => tr[i].1
  have hlu : ∀ i, lk i ≤ uk i := fun i => ((hv'.2 s a).1 i).2
  have hk : 0 < k := pos_of_sum (hv'.2 s a).2.2
  obtain ⟨hb, hsum, -, h1, h2⟩ := boxFill_spec lk uk 1 yk hk hlu (hv'.2 s a).2.1 (hv'.2 s a).2.2
  set b := Exec.boxFill lk uk 1 yk
  set θ := Exec.theta lk uk 1 yk
  -- the oracle value
  have hval : D.oracle.spec.calq x s a = ∑ i, b i * yk i := by
    have hbe := boxFill_eq lk uk yk 1
    have hy : (Vector.ofFn fun i : Fin k => (Vector.ofFn x)[tr[i].1]) = Vector.ofFn yk := by
      ext i hi; simp [yk]
    simp only [Oracle.spec, SparseData.oracle, sparseValue, vsum_eq]
    rw [hy]
    refine sum_congr rfl fun i _ => ?_
    rw [show (Impl.boxFill (Vector.ofFn fun i : Fin tr.size => tr[i].2.1)
      (Vector.ofFn fun i : Fin tr.size => tr[i].2.2) 1 (Vector.ofFn yk))[i] = b i from
      congrFun hbe i]
    simp [yk]
  -- the optimal distribution, extended by zero outside the support
  set δ0 : Fin n → ℝ := fun t => ∑ i, if σ i = t then (b i : ℝ) else 0
  have hcast : ∀ (f : Fin k → ℚ) (t : Fin n),
      ((∑ i, if σ i = t then f i else 0 : ℚ) : ℝ) = ∑ i, if σ i = t then (f i : ℝ) else 0 :=
    fun f t => by rw [Rat.cast_sum]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have hlo : ∀ t, (D.toExec.lo s a t : ℝ) = ∑ i, if σ i = t then (lk i : ℝ) else 0 :=
    fun t => hcast lk t
  have hhi : ∀ t, (D.toExec.hi s a t : ℝ) = ∑ i, if σ i = t then (uk i : ℝ) else 0 :=
    fun t => hcast uk t
  have hsum0 : ∑ t, δ0 t = 1 := by
    simp only [δ0]; rw [sum_fiber]; exact_mod_cast hsum
  have hmem : δ0 ∈ (D.toExec.toRMDP (valid_spec hv)).P s a := by
    refine ⟨⟨fun t => sum_nonneg fun i _ => ?_, hsum0⟩, fun t => ⟨?_, ?_⟩⟩
    · split_ifs
      · exact_mod_cast ((hv'.2 s a).1 i).1.trans (hb i).1
      · exact le_rfl
    · rw [hlo]; exact sum_le_sum fun i _ => by
        split_ifs
        · exact_mod_cast (hb i).1
        · exact le_rfl
    · rw [hhi]; exact sum_le_sum fun i _ => by
        split_ifs
        · exact_mod_cast (hb i).2
        · exact le_rfl
  rw [q_eq_of_min _ _ s a δ0 hmem fun δ hδ => ?_]
  · rw [hval, ex]
    simp only [δ0, toR_apply, sum_mul]
    rw [Finset.sum_comm]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (σ i) (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
    simp [yk, σ]
  · refine box_opt (fun t => (D.toExec.lo s a t : ℝ)) (fun t => (D.toExec.hi s a t : ℝ)) δ0 δ
      (toR x) (θ : ℝ) (fun t ht => ?_) (fun t ht => ?_) hδ.2 (by rw [hsum0, hδ.1.2])
    · rw [hhi]; refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · have : yk i < θ := by
          simp only [toR_apply] at ht; simp only [yk, σ] at h ⊢; rw [h]; exact_mod_cast ht
        rw [h1 i this]
      · rfl
    · rw [hlo]; refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · have : θ < yk i := by
          simp only [toR_apply] at ht; simp only [yk, σ] at h ⊢; rw [h]; exact_mod_cast ht
        rw [h2 i this]
      · rfl

variable [NeZero m]

/-- **Soundness of the fast ERVI on checked sparse data.** -/
theorem ervi_sound_of_valid (hv : D.valid = true) {ε : ℚ} (hε : 0 < ε) {fuel : ℕ}
    {L U : Vector ℚ n} (hrun : D.oracle.ervi ε fuel = some (L, U))
    (hV : (D.toExec.toRMDP (valid_spec hv)).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP (valid_spec hv)).V ∧
      (D.toExec.toRMDP (valid_spec hv)).V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  D.oracle.ervi_sound (correct hv) hε hrun hV

/-- **Termination of the fast ERVI on checked sparse data.** -/
theorem ervi_terminates_of_valid (hv : D.valid = true)
    (hV : (D.toExec.toRMDP (valid_spec hv)).FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.oracle.ervi ε fuel).isSome :=
  D.oracle.ervi_terminates (correct hv) hV hε

end SparseData

end RobustVI.Impl
