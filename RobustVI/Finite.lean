import RobustVI.Basic

/-!
# Deciding whether the value is finite

`FiniteValue` (the Bellman iterates from `0` are bounded) is the standing assumption of ERVI.
This file gives two certificates that settle it either way; `Impl/Finite.lean` computes one of
them with oracle calls only.

* `FinCert stage`: every state-action pair either has a zero-reward `δ` that stays within the
  stages `≤` its own, or has a `δ` that reaches a strictly lower stage. Then
  `ℬ x ≤ x` for an explicit `x ≥ 0` built from the stages, so the value is finite
  (`finiteValue_of_finCert`).
* `InfCert G lev`: from every state of a nonempty `G` the player has an action whose
  distributions all stay in `G` and either collects positive reward (`lev = 0`) or all reach a
  lower level. Then the iterates grow without bound on `G` (`not_finiteValue_of_infCert`).
-/

open Finset

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RobustVI

variable {S Act : Type*} [Fintype S]

lemma ex_le_of_supp {δ x : S → ℝ} (hδ : IsDist δ) {c : ℝ} (h : ∀ s ∈ supp δ, x s ≤ c) :
    ex δ x ≤ c := by
  have := le_ex_of_supp hδ (x := fun s => -x s) (c := -c) fun s hs => neg_le_neg (h s hs)
  simp only [ex, mul_neg, sum_neg_distrib] at this
  simp only [ex]; linarith

lemma ex_mono_supp {δ x y : S → ℝ} (hδ : IsDist δ) (h : ∀ s ∈ supp δ, x s ≤ y s) :
    ex δ x ≤ ex δ y := sum_le_sum fun s _ => by
  by_cases hs : δ s = 0
  · simp [hs]
  · exact mul_le_mul_of_nonneg_left (h s hs) (hδ.1 s)

/-- `ex δ x ≤ δ t · x t + (1 - δ t) · F` when `x ≤ F`. -/
lemma ex_le_single {δ x : S → ℝ} (hδ : IsDist δ) {F : ℝ} (hF : ∀ s, x s ≤ F) (t : S) :
    ex δ x ≤ δ t * x t + (1 - δ t) * F := by
  have h1 : ex δ x ≤ ex δ (fun u => F + if u = t then x t - F else 0) :=
    ex_mono hδ fun u => by split_ifs with h <;> [subst h; skip] <;> linarith [hF u]
  have h2 : ex δ (fun u => F + if u = t then x t - F else 0) = F + δ t * (x t - F) := by
    simp only [ex, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [← sum_mul, hδ.2, one_mul]
  linarith

lemma ex_indicator_add {δ : S → ℝ} (hδ : IsDist δ) (m c : ℝ) (L : Set S) :
    ex δ (fun u => m + c * if u ∈ L then 1 else 0) =
      m + c * ex δ (fun u => if u ∈ L then 1 else 0) := by
  simp only [ex, mul_add, sum_add_distrib]
  rw [← sum_mul, hδ.2, one_mul, mul_sum]
  congr 1; exact sum_congr rfl fun u _ => by ring

lemma prod_le_self {ι : Type*} [Fintype ι] (e : ι → ℝ) (h0 : ∀ i, 0 ≤ e i)
    (h1 : ∀ i, e i ≤ 1) (i : ι) : ∏ j, e j ≤ e i := by
  rw [← mul_prod_erase univ e (mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j)

namespace RMDP

variable (M : RMDP S Act)

/-- Finiteness certificate: a stage function under which nature can always either stay at no
higher stage without reward, or move to a lower stage with positive probability. -/
def FinCert (stage : S → ℕ) : Prop :=
  ∀ s a, (M.r s = 0 ∧ ∃ δ ∈ M.P s a, ∀ t ∈ supp δ, stage t ≤ stage s) ∨
    (∃ δ ∈ M.P s a, ∃ t ∈ supp δ, stage t < stage s)

/-- Infinity certificate: in `G` the player can stay forever and, level by level, reach positive
reward with positive probability. -/
def InfCert (G : Set S) (lev : S → ℕ) : Prop :=
  ∀ s ∈ G, ∃ a, (∀ δ ∈ M.P s a, supp δ ⊆ G) ∧
    ((lev s = 0 ∧ 0 < M.r s) ∨ (∀ δ ∈ M.P s a, ∃ t ∈ supp δ, t ∈ G ∧ lev t < lev s))

/-- An action is safe for `L` (all its distributions stay in `L`) iff the worst-case
probability of staying in `L` is `1`. -/
theorem one_le_q_iff (s : S) (a : Act) (L : Set S) :
    1 ≤ M.q (fun u => if u ∈ L then 1 else 0) s a ↔ ∀ δ ∈ M.P s a, supp δ ⊆ L := by
  constructor
  · intro h δ hδ t ht
    have hd := M.P_dist s a δ hδ
    by_contra htL
    have h1 := (M.q_le (x := fun u => if u ∈ L then 1 else 0) hδ)
    have h2 : ex δ (fun u => if u ∈ L then 1 else 0) < 1 := by
      have hle := ex_le_single (F := 1) (x := fun u => if u ∈ L then (1 : ℝ) else 0) hd
        (fun u => by split_ifs <;> norm_num) t
      have hdt : 0 < δ t := lt_of_le_of_ne (hd.1 t) (Ne.symm ht)
      simp only [htL, if_false, mul_zero, zero_add] at hle
      linarith
    linarith
  · intro h
    obtain ⟨δ, hδ, he, -⟩ := M.exists_min (fun u => if u ∈ L then (1 : ℝ) else 0) s a
    rw [← he]
    have hd := M.P_dist s a δ hδ
    refine le_of_eq (Eq.symm ((sum_congr rfl fun u _ => ?_).trans hd.2))
    by_cases hu : δ u = 0
    · simp [hu]
    · have : u ∈ L := h δ hδ hu
      simp [this]

variable [Fintype Act] [Nonempty Act]

/-- A finite super-solution bounds the iterates. -/
theorem finiteValue_of_superSol {x : S → ℝ} (hx : 0 ≤ x) (hB : M.B x ≤ x) : M.FiniteValue := by
  have : ∀ n, M.B^[n] 0 ≤ x := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (M.B_mono ih).trans hB
  exact fun s => ⟨x s, by rintro _ ⟨n, rfl⟩; exact this n s⟩

section fin

variable {p F R : ℝ}

/-- The gap `F - x` at stage `k`. -/
private def gap (p F R : ℝ) (k : ℕ) : ℝ := p ^ k * F - R * k

private lemma gap_succ (hp1 : p ≤ 1) (hR : 0 ≤ R) (k : ℕ) :
    gap p F R (k + 1) ≤ p * gap p F R k - R := by
  simp only [gap, pow_succ]; push_cast
  nlinarith [mul_le_mul_of_nonneg_left hp1 (mul_nonneg hR (Nat.cast_nonneg k : (0 : ℝ) ≤ k))]

private lemma gap_anti (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR : 0 ≤ R) (hF : 0 ≤ F) :
    Antitone (gap p F R) := antitone_nat_of_succ_le fun k => by
  simp only [gap]; push_cast
  have : p ^ (k + 1) ≤ p ^ k := pow_le_pow_of_le_one hp0 hp1 (Nat.le_succ k)
  nlinarith

end fin

/-- **A finiteness certificate implies a finite value.** -/
theorem finiteValue_of_finCert {stage : S → ℕ} (h : M.FinCert stage) : M.FiniteValue := by
  -- a uniform lower bound on the probability of moving down
  have h' : ∀ sa : S × Act, ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      ((M.r sa.1 = 0 ∧ ∃ δ ∈ M.P sa.1 sa.2, ∀ t ∈ supp δ, stage t ≤ stage sa.1) ∨
        (∃ δ ∈ M.P sa.1 sa.2, ∃ t ∈ supp δ, stage t < stage sa.1 ∧ e ≤ δ t)) := by
    rintro ⟨s, a⟩
    rcases h s a with h1 | ⟨δ, hδ, t, ht, hlt⟩
    · exact ⟨1, one_pos, le_rfl, Or.inl h1⟩
    · have hd := M.P_dist s a δ hδ
      have hpos : 0 < δ t := lt_of_le_of_ne (hd.1 t) (Ne.symm ht)
      exact ⟨min 1 (δ t), lt_min one_pos hpos, min_le_left _ _,
        Or.inr ⟨δ, hδ, t, ht, hlt, min_le_right _ _⟩⟩
  choose e he0 he1 hcase using h'
  set p := ∏ sa, e sa
  have hp0 : 0 < p := prod_pos fun sa _ => he0 sa
  have hp1 : p ≤ 1 := prod_le_one₀ (fun sa _ => (he0 sa).le) fun sa _ => he1 sa
  have hpe : ∀ sa, p ≤ e sa := prod_le_self e (fun sa => (he0 sa).le) he1
  set R := ∑ s, M.r s
  have hR : 0 ≤ R := sum_nonneg fun s _ => M.r_nonneg s
  have hrR : ∀ s, M.r s ≤ R := fun s => single_le_sum (fun s _ => M.r_nonneg s) (mem_univ s)
  set K := univ.sup stage
  have hK : ∀ s, stage s ≤ K := fun s => le_sup (mem_univ s)
  set F := R * K / p ^ K
  have hpK : 0 < p ^ K := pow_pos hp0 K
  have hF : 0 ≤ F := div_nonneg (mul_nonneg hR (Nat.cast_nonneg K)) hpK.le
  have hanti := gap_anti hp0.le hp1 hR hF
  have hgap0 : ∀ k ≤ K, 0 ≤ gap p F R k := fun k hk => by
    have h1 := hanti hk
    have h2 : gap p F R K = 0 := by simp only [gap, F]; field_simp; ring
    linarith
  set f : ℕ → ℝ := fun k => F - gap p F R k
  have hfmono : Monotone f := fun i j hij => by simp only [f]; linarith [hanti hij]
  set x : S → ℝ := fun s => f (stage s)
  have hxF : ∀ s, x s ≤ F := fun s => by simp only [x, f]; linarith [hgap0 _ (hK s)]
  have hx0 : 0 ≤ x := fun s => by
    have := hfmono (Nat.zero_le (stage s))
    have h0 : f 0 = 0 := by simp [f, gap]
    simp only [Pi.zero_apply, x]; linarith
  refine M.finiteValue_of_superSol hx0 fun s => ?_
  obtain ⟨a, ha⟩ := M.exists_B_eq x s
  rw [ha]
  rcases hcase (s, a) with ⟨hr, δ, hδ, hst⟩ | ⟨δ, hδ, t, ht, hlt, hpt⟩
  · rw [hr, zero_add]
    exact (M.q_le hδ).trans (ex_le_of_supp (M.P_dist s a δ hδ) fun t ht => hfmono (hst t ht))
  · simp only at hlt hpt hδ ht
    have hd := M.P_dist s a δ hδ
    obtain ⟨k, hk⟩ : ∃ k, stage s = k + 1 := ⟨stage s - 1, by omega⟩
    have h1 := ex_le_single hd hxF t
    have hxt : x t ≤ f k := hfmono (by omega)
    have hpt' : p ≤ δ t := (hpe (s, a)).trans hpt
    have hfk : f k ≤ F := by simp only [f]; linarith [hgap0 k (by have := hK s; omega)]
    have hδt1 : δ t ≤ 1 := by
      have := single_le_sum (fun u _ => hd.1 u) (mem_univ t); rw [hd.2] at this; exact this
    have h2 : δ t * x t + (1 - δ t) * F ≤ F - p * gap p F R k := by
      simp only [f] at hxt hfk
      nlinarith [hd.1 t]
    have h3 := gap_succ (F := F) hp1 hR k
    show M.r s + M.q x s a ≤ f (stage s)
    rw [hk]; simp only [f]
    linarith [M.q_le (x := x) hδ, hrR s]

/-- **An infinity certificate on a nonempty set implies an infinite value.** -/
theorem not_finiteValue_of_infCert {G : Set S} {lev : S → ℕ} (h : M.InfCert G lev)
    (hne : G.Nonempty) : ¬ M.FiniteValue := by
  set ind : Set S → S → ℝ := fun L u => if u ∈ L then 1 else 0
  set Lw : S → Set S := fun s => {t | t ∈ G ∧ lev t < lev s}
  have h' : ∀ s, ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ (s ∈ G → ∃ a, (∀ δ ∈ M.P s a, supp δ ⊆ G) ∧
      ((lev s = 0 ∧ e ≤ M.r s) ∨ e ≤ M.q (ind (Lw s)) s a)) := by
    intro s
    by_cases hs : s ∈ G
    · obtain ⟨a, hsafe, h0 | hhit⟩ := h s hs
      · exact ⟨min 1 (M.r s), lt_min one_pos h0.2, min_le_left _ _,
          fun _ => ⟨a, hsafe, Or.inl ⟨h0.1, min_le_right _ _⟩⟩⟩
      · obtain ⟨δ, hδ, he, -⟩ := M.exists_min (ind (Lw s)) s a
        obtain ⟨t, ht, htL⟩ := hhit δ hδ
        have hd := M.P_dist s a δ hδ
        have hpos : 0 < M.q (ind (Lw s)) s a := by
          rw [← he]
          have h1 := ex_le_single (F := 0) (x := fun u => -ind (Lw s) u) hd
            (fun u => by simp only [ind]; split_ifs <;> norm_num) t
          have hdt : 0 < δ t := lt_of_le_of_ne (hd.1 t) (Ne.symm ht)
          have : ind (Lw s) t = 1 := by simp [ind, Lw, htL]
          simp only [ex, mul_neg, sum_neg_distrib, this] at h1
          simp only [ex]; nlinarith
        exact ⟨min 1 (M.q (ind (Lw s)) s a), lt_min one_pos hpos, min_le_left _ _,
          fun _ => ⟨a, hsafe, Or.inr (min_le_right _ _)⟩⟩
    · exact ⟨1, one_pos, le_rfl, fun h => absurd h hs⟩
  choose e he0 he1 hcase using h'
  set p := ∏ s, e s
  have hp0 : 0 < p := prod_pos fun s _ => he0 s
  have hp1 : p ≤ 1 := prod_le_one₀ (fun s _ => (he0 s).le) fun s _ => he1 s
  have hpe : ∀ s, p ≤ e s := prod_le_self e (fun s => (he0 s).le) he1
  have hpow : ∀ i j : ℕ, i ≤ j → p ^ j ≤ p ^ i := fun i j hij =>
    pow_le_pow_of_le_one hp0.le hp1 hij
  -- one round of `k` steps raises the values on `G`
  have step : ∀ k (y : S → ℝ) (m : ℝ), 0 ≤ y → (∀ t ∈ G, m ≤ y t) → ∀ s ∈ G,
      m ≤ (M.B^[k] y) s ∧ (lev s < k → m + p ^ (lev s + 1) ≤ (M.B^[k] y) s) := by
    intro k
    induction k with
    | zero => intro y m _ hy s hs; exact ⟨hy s hs, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro y m hy0 hy s hs
      set y' := M.B^[k] y
      have hy'0 : 0 ≤ y' := by
        have : ∀ j, 0 ≤ M.B^[j] y := fun j => by
          induction j with
          | zero => exact hy0
          | succ j ihj => rw [Function.iterate_succ_apply']; exact M.B_nonneg ihj
        exact this k
      have hy' := ih y m hy0 hy
      rw [Function.iterate_succ_apply']
      obtain ⟨a, hsafe, hc⟩ := hcase s hs
      have hq : ∀ c : ℝ, 0 ≤ c → (∀ t ∈ Lw s, m + c ≤ y' t) →
          m + c * M.q (ind (Lw s)) s a ≤ M.q y' s a := fun c hc hL => by
        obtain ⟨δ, hδ, hev, -⟩ := M.exists_min y' s a
        have hd := M.P_dist s a δ hδ
        rw [← hev]
        have h1 : ex δ (fun u => m + c * ind (Lw s) u) ≤ ex δ y' :=
          ex_mono_supp hd fun u hu => by
            have huG := hsafe δ hδ hu
            simp only [ind]; split_ifs with hL'
            · linarith [hL u hL']
            · linarith [(hy' u huG).1]
        rw [ex_indicator_add hd] at h1
        nlinarith [M.q_le (x := ind (Lw s)) hδ]
      have hbase : m ≤ M.q y' s a := by
        simpa using hq 0 le_rfl fun t ht => by simpa using (hy' t ht.1).1
      have hB := M.q_le_B y' s a
      refine ⟨by linarith [M.r_nonneg s], fun hlt => ?_⟩
      rcases hc with ⟨h0, her⟩ | hqe
      · rw [h0]; simp only [zero_add, pow_one]; linarith [hpe s]
      · have hlev : 0 < lev s := by
          by_contra h0
          obtain ⟨-, -, -⟩ := hcase s hs
          -- a level-0 state in the hitting case has no lower state: contradiction
          obtain ⟨δ, hδ⟩ := M.P_nonempty s a
          push Not at h0
          have := M.q_le (x := ind (Lw s)) hδ
          have hz : ex δ (ind (Lw s)) = 0 := by
            simp only [ex, ind, Lw, Set.mem_ofPred_eq]
            exact sum_eq_zero fun u _ => by simp [show ¬ lev u < lev s by omega]
          linarith [he0 s]
        have hL : ∀ t ∈ Lw s, m + p ^ lev s ≤ y' t := fun t ht => by
          have h1 := (hy' t ht.1).2 (by have := ht.2; omega)
          have h2 := hpow (lev t + 1) (lev s) (by have := ht.2; omega)
          linarith
        have h3 := hq _ (pow_pos hp0 _).le hL
        have h4 : p ^ lev s * p ≤ p ^ lev s * M.q (ind (Lw s)) s a :=
          mul_le_mul_of_nonneg_left ((hpe s).trans hqe) (pow_pos hp0 _).le
        rw [pow_succ]; linarith [M.r_nonneg s]
  set K := univ.sup lev + 1
  have hK : ∀ s, lev s < K := fun s => Nat.lt_succ_of_le (le_sup (mem_univ s))
  have grow : ∀ i : ℕ, ∀ s ∈ G, (i : ℝ) * p ^ K ≤ (M.B^[K * i] 0) s := by
    intro i
    induction i with
    | zero => intro s _; simp
    | succ i ih =>
      intro s hs
      have h0 : 0 ≤ M.B^[K * i] (0 : S → ℝ) := by
        have := M.B_iterate_mono (Nat.zero_le (K * i)); simpa using this
      have := (step K _ _ h0 ih s hs).2 (hK s)
      rw [show K * (i + 1) = K + K * i by ring, Function.iterate_add_apply]
      have h5 := hpow (lev s + 1) K (hK s)
      push_cast; linarith
  intro hV
  obtain ⟨s, hs⟩ := hne
  obtain ⟨b, hb⟩ := hV s
  obtain ⟨i, hi⟩ := exists_nat_gt (b / p ^ K)
  have h1 := grow i s hs
  have h2 := hb ⟨K * i, rfl⟩
  have := (div_lt_iff₀ (pow_pos hp0 K)).1 hi
  linarith

end RMDP

end RobustVI
