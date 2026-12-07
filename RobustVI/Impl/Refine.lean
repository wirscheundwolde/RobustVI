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

/-- A stuck for loop (the candidate no longer changes and the check fails) never succeeds. -/
lemma forQ_stuck (U : Fin n → ℚ) (hA : ¬ ∀ s, O.spec.applyQ U s ≤ U s)
    (hU : (fun s => min (U s) (O.spec.applyQ U s)) = U) : ∀ k, O.spec.forQ k U = none
  | 0 => rfl
  | k + 1 => by
    simp only [RatOracle.forQ]
    rw [ite_eq_right hA, memo_eq, hU, forQ_stuck U hA hU k]

variable {A : Vector ℚ n → Vector ℚ n}

lemma forLoop_eq' (hA : ∀ U, get (A U) = O.spec.applyQ (get U)) :
    ∀ (k : ℕ) (U : Vector ℚ n), (forLoop A k U).map get = O.spec.forQ k (get U)
  | 0, U => rfl
  | k + 1, U => by
    have hiff : (∀ s : Fin n, (A U)[s] ≤ U[s]) ↔ ∀ s, O.spec.applyQ (get U) s ≤ get U s := by
      simp only [← hA, get_apply]
    have hmin : get (Vector.ofFn fun s => min U[s] (A U)[s]) =
        fun s => min (get U s) (O.spec.applyQ (get U) s) := by
      funext s; simp [← hA]
    simp only [forLoop, RatOracle.forQ]
    by_cases h : ∀ s : Fin n, (A U)[s] ≤ U[s]
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), memo_eq]
      by_cases hs : (Vector.ofFn fun s => min U[s] (A U)[s]) = U
      · rw [ite_eq_left hs]
        have hU := hmin; rw [hs] at hU
        rw [← hU]
        exact (forQ_stuck O (get U) (mt hiff.2 h) hU.symm k).symm
      · rw [ite_eq_right hs, forLoop_eq' hA k, hmin]

lemma ceil_eq (q : ℚ) : (-(-q).floor).toNat = ⌈q⌉₊ := by
  rw [← Int.ceil_toNat, ← neg_neg ⌈q⌉, ← Int.floor_neg]
  congr 2

lemma rounds_eq (hA : ∀ U, get (A U) = O.spec.applyQ (get U)) (ε : ℚ) (fuel : ℕ) :
    ∀ (k j : ℕ) (L : Vector ℚ n),
      (O.rounds A ε fuel k j L).map (Prod.map get get) = O.spec.roundsQ ε fuel k j (get L)
  | 0, j, L => rfl
  | k + 1, j, L => by
    simp only [rounds, RatOracle.roundsQ]
    have hi := O.inner_eq (epsI ε j) fuel L
    rw [show epsI ε j = RatOracle.epsQ ε j from rfl] at hi ⊢
    rcases h : O.inner (RatOracle.epsQ ε j) fuel L with _ | L'
    · rw [h] at hi; rw [← hi]; rfl
    · rw [h] at hi; rw [← hi]
      simp only [Option.map_some]
      have hf := O.forLoop_eq' hA (-(-(1 / RatOracle.epsQ ε j)).floor).toNat
        (Vector.ofFn fun s => L'[s] + ε)
      rw [ceil_eq] at hf
      rw [ceil_eq, memo_eq, show (fun s => get L' s + ε) = get (Vector.ofFn fun s => L'[s] + ε) by
        simp, ← hf]
      rcases forLoop A ⌈1 / RatOracle.epsQ ε j⌉₊ (Vector.ofFn fun s => L'[s] + ε) with _ | U
      · simp only [Option.map_none]; exact rounds_eq hA ε fuel k (j + 1) L'
      · rfl

lemma erviWith_eq (hA : ∀ U, get (A U) = O.spec.applyQ (get U)) (ε : ℚ) (fuel : ℕ) :
    (O.erviWith A ε fuel).map (Prod.map get get) = O.spec.erviQ ε fuel := by
  rw [erviWith, rounds_eq O hA, RatOracle.erviQ]
  congr 1; funext s; simp

/-- **Soundness of ERVI with any exact implementation `A` of `𝒜`.** -/
theorem erviWith_sound {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    (hA : ∀ U, get (A U) = O.spec.applyQ (get U)) {ε : ℚ} (hε : 0 < ε)
    {fuel : ℕ} {L U : Vector ℚ n} (h : O.erviWith A ε fuel = some (L, U)) (hV : M.FiniteValue) :
    toR (get L) ≤ M.V ∧ M.V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  RatOracle.erviQ_sound hO hε (by rw [← erviWith_eq O hA, h]; rfl) hV

/-- **Termination of ERVI with any exact implementation `A` of `𝒜`.** -/
theorem erviWith_terminates {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    (hA : ∀ U, get (A U) = O.spec.applyQ (get U)) (hV : M.FiniteValue)
    {ε : ℚ} (hε : 0 < ε) : ∃ fuel, (O.erviWith A ε fuel).isSome := by
  obtain ⟨fuel, h⟩ := RatOracle.erviQ_terminates hO hV hε
  exact ⟨fuel, by rw [← erviWith_eq O hA, Option.isSome_map] at h; exact h⟩

/-- **Soundness of the fast ERVI.** -/
theorem ervi_sound {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) {ε : ℚ} (hε : 0 < ε)
    {fuel : ℕ} {L U : Vector ℚ n} (h : O.ervi ε fuel = some (L, U)) (hV : M.FiniteValue) :
    toR (get L) ≤ M.V ∧ M.V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  O.erviWith_sound hO O.sound_eq hε h hV

/-- **Termination of the fast ERVI.** -/
theorem ervi_terminates {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (hV : M.FiniteValue)
    {ε : ℚ} (hε : 0 < ε) : ∃ fuel, (O.ervi ε fuel).isSome :=
  O.erviWith_terminates hO O.sound_eq hV hε

/-! ### The worklist implementation of `𝒜` -/

/-- Locality: the oracle's answer at `(s, a)` may depend on the value at `t` only if
`(s, a) ∈ aff[t]`. -/
def Local (aff : Array (List (Fin n × Fin m))) : Prop :=
  ∀ (cv cv' : Vector ℚ n) (t s : Fin n) (a : Fin m), (∀ u, u ≠ t → cv[u] = cv'[u]) →
    (s, a) ∉ (aff[t.val]?).getD [] → O.calq cv s a = O.calq cv' s a

/-- The set coded by a 0/1 vector (`cv[s] = 0` iff `s ∈ T`). -/
def tc (cv : Vector ℚ n) : Finset (Fin n) := univ.filter fun s => cv[s] = 0

/-- `cv` is a 0/1 vector. -/
def Bin (cv : Vector ℚ n) : Prop := ∀ s : Fin n, cv[s] = 0 ∨ cv[s] = 1

lemma ofFn_indicQ_tc {cv : Vector ℚ n} (hc : Bin cv) :
    Vector.ofFn (RatOracle.indicQ (tc cv)) = cv := by
  ext i hi
  have := hc ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  rcases this with h | h <;> simp [RatOracle.indicQ, tc, h]

lemma set_get (cv : Vector ℚ n) (s t : Fin n) (y : ℚ) :
    (cv.set s.val y s.isLt)[t] = if s = t then y else cv[t] := by
  rw [Fin.getElem_fin, Vector.getElem_set]
  by_cases h : s = t
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

lemma escapes_iff_pair {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M) (x : Vector ℚ n)
    (lam : ℚ) {cv : Vector ℚ n} (hc : Bin cv) (s : Fin n) :
    M.Escapes (toR (get x)) lam ↑(tc cv) s ↔ ∃ a, lam ≤ (O.table x)[s][a] ∧ 0 < O.calq cv s a := by
  rw [← RatOracle.escB_iff hO (get x) lam (tc cv) s]
  simp only [RatOracle.escB, decide_eq_true_eq, spec_calq, table_get]
  simp only [spec, ofFn_indicQ_tc hc]

theorem sweepFast_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) (x : Vector ℚ n) (lam : ℚ) :
    ∀ (k : ℕ) (pend : List (Fin n × Fin m)) (cv v cv' v' : Vector ℚ n),
      O.sweepFast aff (O.table x) lam k pend cv v = some (cv', v') → Bin cv →
      (∀ (s : Fin n) (a : Fin m), cv[s] = 0 → lam ≤ (O.table x)[s][a] → 0 < O.calq cv s a → (s, a) ∈ pend) →
      M.SweepRun (toR (get x)) lam (tc cv) (toR (get v)) (toR (get v')) ∧ Bin cv' ∧
      (∀ (s : Fin n) (a : Fin m), cv'[s] = 0 → lam ≤ (O.table x)[s][a] → O.calq cv' s a ≤ 0) ∧
      (∀ s : Fin n, cv[s] ≠ 0 → cv'[s] = cv[s]) ∧
      (∀ s : Fin n, v'[s] = if cv[s] = 0 ∧ cv'[s] ≠ 0 then lam else v[s])
  | 0, _, _, _, _, _, h, _, _ => by simp [sweepFast] at h
  | k + 1, [], cv, v, cv', v', h, hc, hp => by
    simp only [sweepFast, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.done ?_, hc, fun s a h1 h2 => not_lt.1 fun h3 => by simpa using hp s a h1 h2 h3,
      fun _ _ => rfl, fun s => by simp⟩
    rintro ⟨s, hs, he⟩
    obtain ⟨a, h1, h2⟩ := (O.escapes_iff_pair hO x lam hc s).1 he
    simpa using hp s a (by simpa [tc] using hs) h1 h2
  | k + 1, (s, a) :: rest, cv, v, cv', v', h, hc, hp => by
    simp only [sweepFast] at h
    split_ifs at h with hcond
    · obtain ⟨hcs, hq, hpos⟩ := hcond
      have hc1 : ∀ t, (cv.set s.val 1 s.isLt)[t] = if s = t then 1 else cv[t] :=
        fun t => set_get cv s t 1
      have hv1 : ∀ t, (v.set s.val lam s.isLt)[t] = if s = t then lam else v[t] :=
        fun t => set_get v s t lam
      have hbin1 : Bin (cv.set s.val 1 s.isLt) := fun t => by
        rw [hc1]; split_ifs
        · exact Or.inr rfl
        · exact hc t
      have hp1 : ∀ p b, (cv.set s.val 1 s.isLt)[p] = 0 → lam ≤ (O.table x)[p][b] →
          0 < O.calq (cv.set s.val 1 s.isLt) p b →
          (p, b) ∈ ((aff[s.val]?).getD []).filter (fun p => decide
            ((cv.set s.val 1 s.isLt)[p.1] = 0 ∧ lam ≤ (O.table x)[p.1][p.2])) ++ rest := by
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
      obtain ⟨hrun, hbin', hend, hpres, hval⟩ :=
        sweepFast_spec hO hloc x lam k _ _ _ cv' v' h hbin1 hp1
      refine ⟨.step s (mem_filter.2 ⟨mem_univ _, hcs⟩) ((O.escapes_iff_pair hO x lam hc s).2 ⟨a, hq, hpos⟩) ?_,
        hbin', hend, ?_, ?_⟩
      · have hT : (tc cv).erase s = tc (cv.set s.val 1 s.isLt) := by
          ext t
          simp only [tc, mem_erase, mem_filter, mem_univ, true_and, hc1]
          by_cases h : s = t
          · subst h; simp
          · simp [h, Ne.symm h]
        have hV : Function.update (toR (get v)) s (lam : ℝ) = toR (get (v.set s.val lam s.isLt)) := by
          funext t
          by_cases h : t = s
          · subst h; simp [hv1]
          · simp [Function.update_of_ne h, hv1, Ne.symm h]
        rw [← hT, ← hV] at hrun; convert hrun using 2
      · intro t ht
        have hst : s ≠ t := by rintro rfl; exact ht hcs
        rw [hpres t (by rw [hc1, ite_eq_right hst]; exact ht), hc1, ite_eq_right hst]
      · intro t
        rw [hval t, hv1, hc1]
        by_cases hst : s = t
        · subst hst
          have : cv'[s] = 1 := by
            rw [hpres s (by rw [hc1, ite_eq_left rfl]; exact one_ne_zero), hc1, ite_eq_left rfl]
          simp [hcs, this]
        · simp [hst]
    · have hp' : ∀ p b, cv[p] = 0 → lam ≤ (O.table x)[p][b] → 0 < O.calq cv p b →
          (p, b) ∈ rest := by
        intro p b h1 h2 h3
        rcases List.mem_cons.1 (hp p b h1 h2 h3) with h' | h'
        · simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact absurd ⟨h1, h2, h3⟩ hcond
        · exact h'
      exact sweepFast_spec hO hloc x lam k rest cv v cv' v' h hc hp'

theorem sweepAll_spec {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) (x : Vector ℚ n) (fuel : ℕ) :
    ∀ (gs : List (ℚ × List (Fin n × Fin m))) (cv v u : Vector ℚ n) (μ : ℚ),
      O.sweepAll aff (O.table x) fuel gs cv v = some u →
      (gs.map Prod.fst).Pairwise (· > ·) → (∀ g ∈ gs, 0 < g.1 ∧ g.1 < μ) →
      (∀ (s : Fin n) (a : Fin m), O.rq[s] = 0 → 0 < (O.table x)[s][a] → (O.table x)[s][a] < μ →
        ∃ g ∈ gs, g.1 = (O.table x)[s][a] ∧ (s, a) ∈ g.2) →
      Bin cv → (∀ s : Fin n, cv[s] = 0 → O.rq[s] = 0 ∧ v[s] = 0) →
      (∀ s : Fin n, cv[s] ≠ 0 → O.rq[s] = 0 → μ ≤ v[s]) →
      (∀ s : Fin n, O.rq[s] = 0 → 0 ≤ v[s]) →
      (∀ (s : Fin n) (a : Fin m), cv[s] = 0 → μ ≤ (O.table x)[s][a] → O.calq cv s a ≤ 0) →
      M.FoldRun (toR (get x)) (gs.map fun g => (g.1 : ℝ)) (toR (get v)) (toR (get u)) ∧
        ∀ s : Fin n, O.rq[s] = 0 → 0 ≤ u[s]
  | [], cv, v, u, μ, h, _, _, _, _, _, _, hZ, _ => by
    simp only [sweepAll, Option.some.injEq] at h
    subst h
    exact ⟨.nil, hZ⟩
  | (lam, ps) :: gs, cv, v, u, μ, h, hpw, hkey, hcomp, hc, hB, hC, hZ, hD => by
    simp only [sweepAll] at h
    rcases hs : O.sweepFast aff (O.table x) lam fuel ps cv v with _ | ⟨c1, v1⟩
    · rw [hs] at h; simp at h
    rw [hs] at h
    simp only at h
    have hlam := hkey (lam, ps) List.mem_cons_self
    simp only [List.map_cons, List.pairwise_cons] at hpw
    have hp : ∀ (s : Fin n) (a : Fin m), cv[s] = 0 → lam ≤ (O.table x)[s][a] → 0 < O.calq cv s a → (s, a) ∈ ps := by
      intro s a h1 h2 h3
      have hlt : (O.table x)[s][a] < μ := lt_of_not_ge fun h4 => absurd (hD s a h1 h4) (not_le.2 h3)
      obtain ⟨g, hg, hg1, hg2⟩ := hcomp s a (hB s h1).1 (hlam.1.trans_le h2) hlt
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hg2
      · exact absurd (hg1 ▸ hpw.1 g.1 (List.mem_map_of_mem hg)) (not_lt.2 h2)
    obtain ⟨hrun, hbin1, hend, hpres, hval⟩ := O.sweepFast_spec hO hloc x lam fuel ps cv v c1 v1 hs hc hp
    have hc1z : ∀ s : Fin n, c1[s] = 0 → cv[s] = 0 := fun s h0 => by
      by_contra h'; rw [hpres s h'] at h0; exact h' h0
    obtain ⟨hfold, hu⟩ := sweepAll_spec hO hloc x fuel gs c1 v1 u lam h hpw.2
      (fun g hg => ⟨(hkey g (List.mem_cons_of_mem _ hg)).1, hpw.1 g.1 (List.mem_map_of_mem hg)⟩)
      (fun s a h1 h2 h3 => by
        obtain ⟨g, hg, hg1, hg2⟩ := hcomp s a h1 h2 (h3.trans hlam.2)
        rcases List.mem_cons.1 hg with rfl | hg
        · exact absurd hg1 (ne_of_gt h3)
        · exact ⟨g, hg, hg1, hg2⟩)
      hbin1
      (fun s h0 => by
        have := hc1z s h0
        refine ⟨(hB s this).1, ?_⟩
        rw [hval s]; simp [this, h0, (hB s this).2])
      (fun s h1 h2 => by
        rw [hval s]
        by_cases h0 : cv[s] = 0
        · rw [if_pos ⟨h0, h1⟩]
        · simp only [h0, false_and, ite_false]; exact hlam.2.le.trans (hC s h0 h2))
      (fun s h0 => by
        rw [hval s]; split_ifs
        · exact hlam.1.le
        · exact hZ s h0)
      hend
    refine ⟨.cons ?_ hfold, hu⟩
    have hT : (univ.filter fun s => M.r s = 0 ∧ toR (get v) s < (lam : ℝ)) = tc cv := by
      ext s
      simp only [mem_filter, mem_univ, true_and, tc, toR_apply, get_apply, hO.1 s, spec_rq,
        Rat.cast_eq_zero, Rat.cast_lt]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h0
        exact absurd (hC s h0 h1) (not_le.2 (h2.trans hlam.2))
      · intro h0
        exact ⟨(hB s h0).1, by rw [(hB s h0).2]; exact hlam.1⟩
    rw [hT]; exact hrun

lemma groupDesc_spec {α : Type} : ∀ (l : List (ℚ × α)), l.Pairwise (fun p p' => p'.1 ≤ p.1) →
    ((groupDesc l).map Prod.fst).Pairwise (· > ·) ∧
    (∀ g ∈ groupDesc l, ∃ p, (g.1, p) ∈ l) ∧
    (∀ kp ∈ l, ∃ g ∈ groupDesc l, g.1 = kp.1 ∧ kp.2 ∈ g.2)
  | [], _ => by simp [groupDesc]
  | (k, p) :: rest, hl => by
    rw [List.pairwise_cons] at hl
    obtain ⟨h1, h2, h3⟩ := groupDesc_spec rest hl.2
    have hle : ∀ g ∈ groupDesc rest, g.1 ≤ k := fun g hg => by
      obtain ⟨p', hp'⟩ := h2 g hg; exact hl.1 _ hp'
    rw [groupDesc]
    rcases hg : groupDesc rest with _ | ⟨⟨k', ps⟩, gs⟩
    · refine ⟨by simp, by simp, fun kp hkp => ?_⟩
      rcases List.mem_cons.1 hkp with rfl | hkp
      · simp
      · obtain ⟨g, hg', -⟩ := h3 kp hkp; rw [hg] at hg'; simp at hg'
    · simp only
      rw [hg] at h1 h2 h3 hle
      split_ifs with hkk
      · subst hkk
        refine ⟨by simpa using h1, fun g hg' => ?_, fun kp hkp => ?_⟩
        · rcases List.mem_cons.1 hg' with rfl | hg'
          · exact ⟨p, List.mem_cons_self⟩
          · obtain ⟨p', hp'⟩ := h2 g (List.mem_cons_of_mem _ hg')
            exact ⟨p', List.mem_cons_of_mem _ hp'⟩
        · rcases List.mem_cons.1 hkp with rfl | hkp
          · exact ⟨_, List.mem_cons_self, rfl, List.mem_cons_self⟩
          · obtain ⟨g, hg', hg1, hg2⟩ := h3 kp hkp
            rcases List.mem_cons.1 hg' with rfl | hg'
            · exact ⟨_, List.mem_cons_self, hg1, List.mem_cons_of_mem _ hg2⟩
            · exact ⟨g, List.mem_cons_of_mem _ hg', hg1, hg2⟩
      · have hk' : k' < k := lt_of_le_of_ne (hle _ List.mem_cons_self) (Ne.symm hkk)
        refine ⟨?_, fun g hg' => ?_, fun kp hkp => ?_⟩
        · refine List.Pairwise.cons (fun b hb => ?_) h1
          simp only [List.map_cons, List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact hk'
          · simp only [List.map_cons, List.pairwise_cons] at h1
            exact (h1.1 b hb).trans hk'
        · rcases List.mem_cons.1 hg' with rfl | hg'
          · exact ⟨p, List.mem_cons_self⟩
          · obtain ⟨p', hp'⟩ := h2 g hg'
            exact ⟨p', List.mem_cons_of_mem _ hp'⟩
        · rcases List.mem_cons.1 hkp with rfl | hkp
          · exact ⟨_, List.mem_cons_self, rfl, List.mem_cons_self⟩
          · obtain ⟨g, hg', hg1, hg2⟩ := h3 kp hkp
            exact ⟨g, List.mem_cons_of_mem _ hg', hg1, hg2⟩

omit [NeZero m] in
lemma mem_zpairs (q : Table n m) (kp : ℚ × (Fin n × Fin m)) :
    kp ∈ O.zpairs q ↔ O.rq[kp.2.1] = 0 ∧ 0 < q[kp.2.1][kp.2.2] ∧ kp.1 = q[kp.2.1][kp.2.2] := by
  obtain ⟨k, s, a⟩ := kp
  simp only [zpairs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨s', hs'⟩
    split_ifs at hs' with h0
    · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hs'
      obtain ⟨a', ha'⟩ := hs'
      split_ifs at ha' with hpos
      simp only [Option.some.injEq, Prod.mk.injEq] at ha'
      obtain ⟨rfl, rfl, rfl⟩ := ha'
      exact ⟨h0, hpos, rfl⟩
    · simp at hs'
  · rintro ⟨h0, hpos, he⟩
    refine ⟨s, ?_⟩
    rw [ite_eq_left h0]
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨a, by rw [ite_eq_left hpos, he]⟩

omit [NeZero m] in
lemma groups_spec (q : Table n m) :
    ((O.groups q).map Prod.fst).Pairwise (· > ·) ∧
    (∀ g ∈ O.groups q, ∃ (s : Fin n) (a : Fin m), O.rq[s] = 0 ∧ 0 < q[s][a] ∧ g.1 = q[s][a]) ∧
    (∀ (s : Fin n) (a : Fin m), O.rq[s] = 0 → 0 < q[s][a] → ∃ g ∈ O.groups q, g.1 = q[s][a] ∧ (s, a) ∈ g.2) := by
  have hsort := List.pairwise_mergeSort (le := fun p p' : ℚ × (Fin n × Fin m) => decide (p'.1 ≤ p.1))
    (fun a b cv h1 h2 => by simp only [decide_eq_true_eq] at *; exact h2.trans h1)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (O.zpairs q)
  have hperm := List.mergeSort_perm (O.zpairs q) (fun p p' : ℚ × (Fin n × Fin m) => decide (p'.1 ≤ p.1))
  obtain ⟨h1, h2, h3⟩ := groupDesc_spec _ (hsort.imp fun h => by simpa using h)
  refine ⟨h1, fun g hg => ?_, fun s a h0 hpos => ?_⟩
  · obtain ⟨p, hp⟩ := h2 g hg
    obtain ⟨hz, hq, he⟩ := (O.mem_zpairs q _).1 (hperm.mem_iff.1 hp)
    exact ⟨p.1, p.2, hz, hq, he⟩
  · obtain ⟨g, hg, hg1, hg2⟩ := h3 (q[s][a], (s, a))
      (hperm.mem_iff.2 ((O.mem_zpairs q _).2 ⟨h0, hpos, rfl⟩))
    exact ⟨g, hg, hg1, hg2⟩

lemma foldRun_append {M : RMDP (Fin n) (Fin m)} {X : Fin n → ℝ} :
    ∀ {l₁ l₂ : List ℝ} {v w u : Fin n → ℝ}, M.FoldRun X l₁ v w → M.FoldRun X l₂ w u →
      M.FoldRun X (l₁ ++ l₂) v u
  | [], _, _, _, _, h1, h2 => by cases h1; exact h2
  | _ :: _, _, _, _, _, h1, h2 => by
    cases h1 with
    | cons hs hf => exact .cons hs (foldRun_append hf h2)

lemma foldRun_nonpos {M : RMDP (Fin n) (Fin m)} {X w : Fin n → ℝ}
    (hw : ∀ s : Fin n, M.r s = 0 → 0 ≤ w s) : ∀ l : List ℝ, (∀ μ ∈ l, μ ≤ 0) → M.FoldRun X l w w
  | [], _ => .nil
  | μ :: l, hl => by
    refine .cons (.done ?_) (foldRun_nonpos hw l fun ν hν => hl ν (List.mem_cons_of_mem _ hν))
    rintro ⟨s, hs, -⟩
    obtain ⟨h1, h2⟩ := (mem_filter.1 hs).2
    linarith [hw s h1, hl μ List.mem_cons_self]

/-- **The worklist implementation computes `𝒜`.** -/
theorem toR_soundFast {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) (x : Vector ℚ n) :
    toR (get (O.soundFast aff x)) = M.Aop (toR (get x)) := by
  have hslow : toR (get (O.sound x)) = M.Aop (toR (get x)) := by
    rw [sound_eq, RatOracle.toR_applyQ hO]
  simp only [soundFast]
  split
  · next u hr =>
    set q := O.table x
    obtain ⟨gpw, gkey, gcomp⟩ := O.groups_spec q
    set μ0 : ℚ := 1 + ∑ s : Fin n, ∑ a : Fin m, |q[s][a]|
    have hqμ : ∀ (s : Fin n) (a : Fin m), q[s][a] < μ0 := fun s a => by
      have h1 : |q[s][a]| ≤ ∑ a : Fin m, |q[s][a]| :=
        single_le_sum (f := fun a => |q[s][a]|) (fun _ _ => abs_nonneg _) (mem_univ a)
      have h2 : ∑ a : Fin m, |q[s][a]| ≤ ∑ s : Fin n, ∑ a : Fin m, |q[s][a]| :=
        single_le_sum (f := fun s => ∑ a : Fin m, |q[s][a]|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          (mem_univ s)
      linarith [le_abs_self q[s][a]]
    have hc0 : ∀ s : Fin n, (Vector.ofFn fun s => if O.rq[s] = 0 then (0 : ℚ) else 1)[s] =
        if O.rq[s] = 0 then 0 else 1 := fun s => by simp
    have hv0 : ∀ s : Fin n, (O.init q)[s] = if O.rq[s] = 0 then 0 else O.rq[s] + vmax fun a => q[s][a] :=
      fun s => by simp [init]
    obtain ⟨hfold, hu⟩ := O.sweepAll_spec hO hloc x _ (O.groups q) _ _ u μ0 hr gpw
      (fun g hg => by
        obtain ⟨s, a, -, hpos, he⟩ := gkey g hg
        exact ⟨he ▸ hpos, he ▸ hqμ s a⟩)
      (fun s a h0 hpos _ => gcomp s a h0 hpos)
      (fun s => by rw [hc0]; split_ifs <;> simp)
      (fun s h => by
        rw [hc0] at h; split_ifs at h with h0
        · exact ⟨h0, by rw [hv0, ite_eq_left h0]⟩
        · exact absurd h one_ne_zero)
      (fun s h h0 => by rw [hc0, ite_eq_left h0] at h; exact absurd rfl h)
      (fun s h0 => by rw [hv0, ite_eq_left h0])
      (fun s a _ hle => absurd hle (not_le.2 (hqμ s a)))
    set X := toR (get x)
    have hinit : toR (get (O.init q)) = M.initV X := by
      have hq : qf q = O.spec.calq (get x) := by funext s a; simp [qf, q, table]
      rw [init_eq, hq, RatOracle.toR_initQ hO]
    rw [hinit] at hfold
    set L0 := (((M.Qset X).filter (· ≤ 0)).sort (· ≤ ·)).reverse
    have hL0 : ∀ μ, μ ∈ L0 ↔ μ ∈ M.Qset X ∧ μ ≤ 0 := fun μ => by simp [L0]
    have hfold0 : M.FoldRun X L0 (toR (get u)) (toR (get u)) :=
      foldRun_nonpos (fun s hs => by
        simp only [toR_apply, get_apply]
        rw [hO.1 s, spec_rq, Rat.cast_eq_zero] at hs
        exact_mod_cast hu s hs) L0 fun μ hμ => ((hL0 μ).1 hμ).2
    have hqX : ∀ (s : Fin n) (a : Fin m), M.q X s a = (q[s][a] : ℝ) := fun s a => by
      rw [← hO.2]; simp [q, table]
    refine M.foldRun_list_eq _ ?_ (fun μ => ?_) (foldRun_append hfold hfold0)
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, fun a ha b hb => ?_⟩
      · rw [List.pairwise_map]
        rw [List.pairwise_map] at gpw
        exact gpw.imp fun h => by exact_mod_cast h
      · rw [List.pairwise_reverse]
        exact (sortedLT_sort _).pairwise
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
        obtain ⟨s, a', -, hpos, he⟩ := gkey g hg
        have : (0 : ℝ) < g.1 := by rw [he]; exact_mod_cast hpos
        linarith [((hL0 b).1 hb).2]
    · rw [List.mem_append, hL0]
      simp only [RMDP.Qset, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
      constructor
      · rintro (h | ⟨h, -⟩)
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
          obtain ⟨s, a, h0, -, he⟩ := gkey g hg
          refine ⟨s, a, ?_, by rw [hqX, he]⟩
          rw [hO.1 s, spec_rq, h0, Rat.cast_zero]
        · exact h
      · rintro ⟨s, a, h0, rfl⟩
        by_cases hpos : 0 < M.q X s a
        · left
          have h0' : O.rq[s] = 0 := by rw [hO.1 s, spec_rq] at h0; exact_mod_cast h0
          rw [hqX] at hpos ⊢
          obtain ⟨g, hg, hg1, -⟩ := gcomp s a h0' (by exact_mod_cast hpos)
          exact List.mem_map.2 ⟨g, hg, by rw [hg1]⟩
        · exact Or.inr ⟨⟨s, a, h0, rfl⟩, not_lt.1 hpos⟩
  · exact hslow

lemma soundFast_eq {M : RMDP (Fin n) (Fin m)} (hO : O.spec.Correct M)
    {aff : Array (List (Fin n × Fin m))} (hloc : O.Local aff) (x : Vector ℚ n) :
    get (O.soundFast aff x) = O.spec.applyQ (get x) := by
  have h := (O.toR_soundFast hO hloc x).trans (RatOracle.toR_applyQ hO (get x)).symm
  funext s
  have := congrFun h s
  simp only [toR_apply] at this
  exact_mod_cast this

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

omit [NeZero m] in
/-- `b` extends `a`: same size, and every list only grows. -/
private def Ext (a b : Array (List (Fin n × Fin m))) : Prop :=
  b.size = a.size ∧ ∀ (t : ℕ) p, p ∈ (a[t]?).getD [] → p ∈ (b[t]?).getD []

omit [NeZero m] in
private lemma ext_trans {a b c : Array (List (Fin n × Fin m))} (h1 : Ext a b) (h2 : Ext b c) :
    Ext a c := ⟨h2.1.trans h1.1, fun t p h => h2.2 t p (h1.2 t p h)⟩

omit [NeZero m] in
private lemma ext_modify (a : Array (List (Fin n × Fin m))) (i : ℕ) (q : Fin n × Fin m) :
    Ext a (a.modify i (q :: ·)) := by
  refine ⟨Array.size_modify .., fun t p h => ?_⟩
  rw [Array.getElem?_modify]
  by_cases hit : i = t
  · subst hit
    rw [if_pos rfl]
    cases h' : a[i]? with
    | none => rw [h'] at h; simp at h
    | some l => rw [h'] at h; simp at h ⊢; exact Or.inr h
  · rw [if_neg hit]; exact h

omit [NeZero m] in
private lemma ext_foldl {α : Type} (g : Array (List (Fin n × Fin m)) → α → Array (List (Fin n × Fin m)))
    (hg : ∀ acc x, Ext acc (g acc x)) : ∀ (l : List α) acc, Ext acc (l.foldl g acc)
  | [], _ => ⟨rfl, fun _ _ h => h⟩
  | x :: l, acc => ext_trans (hg acc x) (ext_foldl g hg l _)

omit [NeZero m] in
private lemma foldl_get {α : Type}
    (g : Array (List (Fin n × Fin m)) → α → Array (List (Fin n × Fin m)))
    (hg : ∀ acc x, Ext acc (g acc x)) (P : Array (List (Fin n × Fin m)) → Prop)
    (hP : ∀ a b, Ext a b → P a → P b) (x0 : α)
    (hx0 : ∀ acc, acc.size = n → P (g acc x0)) :
    ∀ (l : List α) acc, x0 ∈ l → acc.size = n → P (l.foldl g acc)
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: l, acc, h, hs => by
    rcases List.mem_cons.1 h with rfl | h
    · exact hP _ _ (ext_foldl g hg l _) (hx0 acc hs)
    · exact foldl_get g hg P hP x0 hx0 l _ h ((hg acc x).1.trans hs)

omit [NeZero m] in
/-- Every support entry is indexed by `aff`. -/
lemma mem_aff {s : Fin n} {a : Fin m} {e : Fin n × ℚ × ℚ} (he : e ∈ D.supp s a) :
    (s, a) ∈ (D.aff[e.1.val]?).getD [] := by
  set P : Array (List (Fin n × Fin m)) → Prop := fun acc => (s, a) ∈ (acc[e.1.val]?).getD []
  have hP : ∀ x y, Ext x y → P x → P y := fun x y h hx => h.2 _ _ hx
  have h3 : ∀ (s' : Fin n) (a' : Fin m) (acc : Array (List (Fin n × Fin m)))
      (x : Fin n × ℚ × ℚ), Ext acc (acc.modify x.1.val ((s', a') :: ·)) :=
    fun s' a' acc x => ext_modify acc x.1.val (s', a')
  have h2 : ∀ s', ∀ acc (x : Fin m), Ext acc ((D.supp s' x).foldl
      (fun acc e => acc.modify e.1.val ((s', x) :: ·)) acc) := fun s' acc x => by
    rw [← Array.foldl_toList]
    exact ext_foldl (fun acc (e : Fin n × ℚ × ℚ) => acc.modify e.1.val ((s', x) :: ·))
      (fun acc e => h3 s' x acc e) _ acc
  have h1 : ∀ acc (x : Fin n), Ext acc ((List.finRange m).foldl (fun acc a =>
      (D.supp x a).foldl (fun acc e => acc.modify e.1.val ((x, a) :: ·)) acc) acc) :=
    fun acc x => ext_foldl _ (h2 x) _ acc
  refine foldl_get _ h1 P hP s (fun acc hs => ?_) _ _ (List.mem_finRange s) (by simp)
  refine foldl_get _ (h2 s) P hP a (fun acc hs' => ?_) _ _ (List.mem_finRange a) hs
  have hmem : e ∈ (D.supp s a).toList := by simpa using he
  have := foldl_get (fun acc (e : Fin n × ℚ × ℚ) => acc.modify e.1.val ((s, a) :: ·))
    (fun acc e => h3 s a acc e) P hP e (fun acc hs'' => by
    simp only [P]
    rw [Array.getElem?_modify, if_pos rfl]
    have : e.1.val < acc.size := by rw [hs'']; exact e.1.isLt
    rw [Array.getElem?_eq_getElem this]
    simp) (D.supp s a).toList acc hmem hs'
  simpa [Array.foldl_toList] using this

omit [NeZero m] in
/-- The oracle answer at `(s, a)` depends only on the support of `(s, a)`. -/
lemma aff_local : D.oracle.Local D.aff := by
  intro cv cv' t s a hc hm
  have hy : ∀ e ∈ D.supp s a, cv[e.1] = cv'[e.1] := by
    intro e he
    refine hc _ fun het => hm ?_
    rw [← het]
    exact D.mem_aff he
  have : (Vector.ofFn fun i : Fin (D.supp s a).size => cv[(D.supp s a)[i].1]) =
      Vector.ofFn fun i : Fin (D.supp s a).size => cv'[(D.supp s a)[i].1] := by
    congr 1; funext i; exact hy _ (Array.getElem_mem _)
  simp only [SparseData.oracle, sparseValue, this]

/-- **Soundness of the fast ERVI on checked sparse data** (worklist `𝒜`, stall exit). -/
theorem ervi_sound_of_valid (hv : D.valid = true) {ε : ℚ} (hε : 0 < ε) {fuel : ℕ}
    {L U : Vector ℚ n} (hrun : D.ervi ε fuel = some (L, U))
    (hV : (D.toExec.toRMDP (valid_spec hv)).FiniteValue) :
    toR (get L) ≤ (D.toExec.toRMDP (valid_spec hv)).V ∧
      (D.toExec.toRMDP (valid_spec hv)).V ≤ toR (get U) ∧ ∀ s : Fin n, U[s] - L[s] ≤ ε :=
  D.oracle.erviWith_sound (correct hv) (D.oracle.soundFast_eq (correct hv) D.aff_local) hε hrun hV

/-- **Termination of the fast ERVI on checked sparse data.** -/
theorem ervi_terminates_of_valid (hv : D.valid = true)
    (hV : (D.toExec.toRMDP (valid_spec hv)).FiniteValue) {ε : ℚ} (hε : 0 < ε) :
    ∃ fuel, (D.ervi ε fuel).isSome :=
  D.oracle.erviWith_terminates (correct hv) (D.oracle.soundFast_eq (correct hv) D.aff_local) hV hε

end SparseData

end RobustVI.Impl
