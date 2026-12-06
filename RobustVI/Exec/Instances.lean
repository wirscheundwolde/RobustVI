import RobustVI.Exec.Generic
import RobustVI.Exec.BoxFill

/-!
# Exact rational oracles: interval sets, `L∞` balls, `L₁` balls

For each kind of uncertainty set we give rational data, a computable oracle, the robust MDP it
describes (`toRMDP`), and a proof that the oracle is correct for it. `L∞` balls are interval
sets (`linf_P` identifies the uncertainty sets).
-/

open Finset

namespace RobustVI

namespace Exec

/-! ### Helpers -/

lemma isCompact_dist {S : Type*} [Fintype S] {C : Set (S → ℝ)} (hC : IsClosed C) :
    IsCompact {δ | IsDist δ ∧ δ ∈ C} := by
  have hK : IsCompact (Set.pi Set.univ fun _ : S => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {δ : S → ℝ | ∀ s, 0 ≤ δ s} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
    have h2 : IsClosed {δ : S → ℝ | ∑ s, δ s = 1} :=
      isClosed_eq (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const
    have : {δ | IsDist δ ∧ δ ∈ C} = ({δ : S → ℝ | ∀ s, 0 ≤ δ s} ∩ {δ | ∑ s, δ s = 1}) ∩ C := by
      ext δ; simp [IsDist, and_assoc]
    rw [this]; exact (h1.inter h2).inter hC
  · rintro δ ⟨hd, -⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact fun s => ⟨hd.1 s, hd.2 ▸ single_le_sum (fun t _ => hd.1 t) (mem_univ s)⟩

lemma q_eq_of_min {S Act : Type*} [Fintype S] (M : RMDP S Act) (x : S → ℝ) (s : S) (a : Act)
    (δ0 : S → ℝ) (h0 : δ0 ∈ M.P s a) (hmin : ∀ δ ∈ M.P s a, ex δ0 x ≤ ex δ x) :
    M.q x s a = ex δ0 x :=
  IsLeast.csInf_eq ⟨⟨δ0, h0, rfl⟩, by rintro _ ⟨δ, h, rfl⟩; exact hmin δ h⟩

variable {n m : ℕ}

lemma pos_of_sum {f : Fin n → ℚ} (h : 1 ≤ ∑ s, f s) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h'
  · simp at h; linarith
  · exact h'

/-! ### Interval uncertainty sets -/

/-- Interval robust MDP: `𝒫(s, α) = {δ ∈ Δ(S) | lo ≤ δ ≤ hi}`. -/
structure IntervalData (n m : ℕ) where
  /-- Rewards. -/
  r : Fin n → ℚ
  /-- Lower bounds. -/
  lo : Fin n → Fin m → Fin n → ℚ
  /-- Upper bounds. -/
  hi : Fin n → Fin m → Fin n → ℚ

namespace IntervalData

variable (D : IntervalData n m)

/-- Validity: nonnegative rewards, `0 ≤ lo ≤ hi`, `∑ lo ≤ 1 ≤ ∑ hi`. -/
def Valid : Prop :=
  (∀ s, 0 ≤ D.r s) ∧ ∀ s a, (∀ t, 0 ≤ D.lo s a t ∧ D.lo s a t ≤ D.hi s a t) ∧
    ∑ t, D.lo s a t ≤ 1 ∧ 1 ≤ ∑ t, D.hi s a t

/-- The optimal response of nature. -/
def resp (x : Fin n → ℚ) (s : Fin n) (a : Fin m) : Fin n → ℚ := boxFill (D.lo s a) (D.hi s a) 1 x

/-- The exact oracle. -/
def oracle : RatOracle n m := ⟨D.r, fun x s a => ∑ t, D.resp x s a t * x t⟩

/-- The uncertainty set as a set of real vectors. -/
def Pset (s : Fin n) (a : Fin m) : Set (Fin n → ℝ) :=
  {δ | IsDist δ ∧ δ ∈ {δ : Fin n → ℝ | ∀ t, (D.lo s a t : ℝ) ≤ δ t ∧ δ t ≤ D.hi s a t}}

variable {D}

lemma resp_spec (h : D.Valid) (x : Fin n → ℚ) (s : Fin n) (a : Fin m) :
    toR (D.resp x s a) ∈ D.Pset s a ∧
      ∃ θ : ℚ, (∀ t, x t < θ → D.resp x s a t = D.hi s a t) ∧
        (∀ t, θ < x t → D.resp x s a t = D.lo s a t) := by
  obtain ⟨hb, hsum, -, h1, h2⟩ := boxFill_spec (D.lo s a) (D.hi s a) 1 x
    (pos_of_sum (h.2 s a).2.2) (fun t => ((h.2 s a).1 t).2) (h.2 s a).2.1 (h.2 s a).2.2
  refine ⟨⟨⟨fun t => ?_, ?_⟩, fun t => ?_⟩, _, h1, h2⟩
  · simp only [toR_apply, resp]; exact_mod_cast ((h.2 s a).1 t).1.trans (hb t).1
  · simp only [toR_apply, resp]; exact_mod_cast hsum
  · simp only [toR_apply, resp]
    exact ⟨by exact_mod_cast (hb t).1, by exact_mod_cast (hb t).2⟩

/-- The robust MDP described by valid interval data. -/
noncomputable def toRMDP (h : D.Valid) : RMDP (Fin n) (Fin m) where
  P := D.Pset
  r s := D.r s
  r_nonneg s := by exact_mod_cast h.1 s
  P_dist _ _ _ hδ := hδ.1
  P_nonempty s a := ⟨_, (resp_spec h (fun _ => 0) s a).1⟩
  P_compact s a := isCompact_dist (by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => (isClosed_le continuous_const (continuous_apply t)).inter
      (isClosed_le (continuous_apply t) continuous_const))

/-- **The interval oracle is correct.** -/
theorem correct [NeZero m] (h : D.Valid) : D.oracle.Correct (D.toRMDP h) := by
  refine ⟨fun s => rfl, fun x s a => ?_⟩
  obtain ⟨hmem, θ, h1, h2⟩ := resp_spec h x s a
  rw [q_eq_of_min (D.toRMDP h) _ s a _ hmem fun δ hδ => ?_]
  · simp [ex, oracle]
  · refine box_opt (fun t => (D.lo s a t : ℝ)) (fun t => (D.hi s a t : ℝ)) _ δ _ (θ : ℝ)
      (fun t ht => by simp only [toR_apply] at ht; simp [h1 t (by exact_mod_cast ht)])
      (fun t ht => by simp only [toR_apply] at ht; simp [h2 t (by exact_mod_cast ht)]) (fun t => (hδ.2 t)) ?_
    rw [hmem.1.2, hδ.1.2]

end IntervalData

/-! ### `L∞` balls (as interval sets) -/

/-- `L∞` robust MDP: `𝒫(s, α) = {δ ∈ Δ(S) | ∀ t, |δ t - μ t| ≤ ρ}`. -/
structure LinfData (n m : ℕ) where
  /-- Rewards. -/
  r : Fin n → ℚ
  /-- Nominal distributions. -/
  mu : Fin n → Fin m → Fin n → ℚ
  /-- Radii. -/
  rho : Fin n → Fin m → ℚ

namespace LinfData

variable (D : LinfData n m)

/-- Validity: nonnegative rewards, `μ` distributions, `ρ ≥ 0`. -/
def Valid : Prop :=
  (∀ s, 0 ≤ D.r s) ∧ ∀ s a, (∀ t, 0 ≤ D.mu s a t) ∧ ∑ t, D.mu s a t = 1 ∧ 0 ≤ D.rho s a

/-- The equivalent interval data. -/
def toInterval : IntervalData n m where
  r := D.r
  lo s a t := max 0 (D.mu s a t - D.rho s a)
  hi s a t := min 1 (D.mu s a t + D.rho s a)

variable {D}

lemma valid_toInterval (h : D.Valid) : D.toInterval.Valid := by
  refine ⟨h.1, fun s a => ?_⟩
  obtain ⟨hμ, hsum, hρ⟩ := h.2 s a
  have hμ1 : ∀ t, D.mu s a t ≤ 1 := fun t => hsum ▸ single_le_sum (fun t _ => hμ t) (mem_univ t)
  have hlo : ∀ t, max 0 (D.mu s a t - D.rho s a) ≤ D.mu s a t := fun t =>
    max_le (hμ t) (by linarith)
  have hhi : ∀ t, D.mu s a t ≤ min 1 (D.mu s a t + D.rho s a) := fun t =>
    le_min (hμ1 t) (by linarith)
  refine ⟨fun t => ⟨le_max_left _ _, (hlo t).trans (hhi t)⟩, ?_, ?_⟩
  · exact hsum ▸ sum_le_sum fun t _ => hlo t
  · exact hsum ▸ sum_le_sum fun t _ => hhi t

/-- The robust MDP of an `L∞` model. -/
noncomputable def toRMDP (h : D.Valid) : RMDP (Fin n) (Fin m) :=
  D.toInterval.toRMDP (valid_toInterval h)

/-- The uncertainty sets of `toRMDP` are exactly the `L∞` balls. -/
theorem linf_P (h : D.Valid) (s : Fin n) (a : Fin m) :
    (D.toRMDP h).P s a = {δ | IsDist δ ∧ ∀ t, |δ t - D.mu s a t| ≤ D.rho s a} := by
  ext δ
  simp only [toRMDP, IntervalData.toRMDP, IntervalData.Pset, toInterval, Set.mem_ofPred_eq]
  refine and_congr_right fun hd => forall_congr' fun t => ?_
  have h1 : δ t ≤ 1 := hd.2 ▸ single_le_sum (fun t _ => hd.1 t) (mem_univ t)
  have h0 := hd.1 t
  push_cast
  rw [abs_sub_le_iff, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨-, h2⟩, -, h3⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; refine ⟨⟨h0, by linarith⟩, h1, by linarith⟩

/-- The exact `L∞` oracle. -/
def oracle (D : LinfData n m) : RatOracle n m := D.toInterval.oracle

/-- **The `L∞` oracle is correct.** -/
theorem correct [NeZero m] (h : D.Valid) : D.oracle.Correct (D.toRMDP h) :=
  IntervalData.correct _

end LinfData

/-! ### `L₁` balls -/

/-- `L₁` robust MDP: `𝒫(s, α) = {δ ∈ Δ(S) | ∑_t |δ t - μ t| ≤ ρ}`. -/
structure L1Data (n m : ℕ) where
  /-- Rewards. -/
  r : Fin n → ℚ
  /-- Nominal distributions. -/
  mu : Fin n → Fin m → Fin n → ℚ
  /-- Radii. -/
  rho : Fin n → Fin m → ℚ

/-- Minimum of a vector (0 if `n = 0`). -/
def vmin (x : Fin n → ℚ) : ℚ :=
  if h : (univ.image x).Nonempty then (univ.image x).min' h else 0

/-- Worst case over an `L₁` ball: move mass `t = min(ρ/2, 1)` to the minimizing state, taking it
from the states with the largest values. -/
def l1Value (μ : Fin n → ℚ) (ρ : ℚ) (x : Fin n → ℚ) : ℚ :=
  let t := min (ρ / 2) 1
  ∑ s, μ s * x s + t * vmin x - ∑ s, boxFill (fun _ => 0) μ t (fun s => -x s) s * x s

theorem l1Value_spec (μ : Fin n → ℚ) (ρ : ℚ) (hμ : ∀ s, 0 ≤ μ s) (hsum : ∑ s, μ s = 1)
    (hρ : 0 ≤ ρ) (x : Fin n → ℚ) :
    ∃ δ0 : Fin n → ℝ, (IsDist δ0 ∧ ∑ s, |δ0 s - μ s| ≤ ρ) ∧ ex δ0 (toR x) = l1Value μ ρ x ∧
      ∀ δ : Fin n → ℝ, IsDist δ → ∑ s, |δ s - μ s| ≤ ρ → ex δ0 (toR x) ≤ ex δ (toR x) := by
  have hn : 0 < n := pos_of_sum hsum.ge
  have hne : (univ.image x).Nonempty := ⟨x ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨smin, -, hsmin⟩ := mem_image.1 ((univ.image x).min'_mem hne)
  have hvmin : vmin x = x smin := by rw [vmin, dif_pos hne, hsmin]
  have hxmin : ∀ s, x smin ≤ x s := fun s => by
    rw [← hvmin, vmin, dif_pos hne]; exact min'_le _ _ (mem_image_of_mem _ (mem_univ s))
  set t := min (ρ / 2) 1 with ht
  have ht0 : 0 ≤ t := le_min (by linarith) zero_le_one
  have ht1 : t ≤ 1 := min_le_right _ _
  set e := boxFill (fun _ => 0) μ t (fun s => -x s)
  obtain ⟨hb, hesum, ⟨s0, hs0⟩, h1, h2⟩ := boxFill_spec (fun _ => 0) μ t (fun s => -x s) hn hμ
    (by simpa using ht0) (by rw [hsum]; exact ht1)
  set θ := theta (fun _ => 0) μ t (fun s => -x s)
  -- real versions
  set μR : Fin n → ℝ := fun s => (μ s : ℝ)
  set eR : Fin n → ℝ := fun s => (e s : ℝ)
  set xR : Fin n → ℝ := toR x
  set tR : ℝ := ((t : ℚ) : ℝ)
  set θx : ℝ := -(θ : ℝ)
  have hμR : ∀ s, 0 ≤ μR s := fun s => by simp [μR, hμ s]
  have hμsum : ∑ s, μR s = 1 := by simp only [μR]; exact_mod_cast hsum
  have heR : ∀ s, 0 ≤ eR s ∧ eR s ≤ μR s := fun s => by
    simp only [eR, μR]; exact ⟨by exact_mod_cast (hb s).1, by exact_mod_cast (hb s).2⟩
  have hesumR : ∑ s, eR s = tR := by simp only [eR, tR]; exact_mod_cast hesum
  have hθx : xR smin ≤ θx := by
    simp only [xR, θx, toR_apply]
    have := hxmin s0; rw [← neg_neg (x s0), hs0] at this
    exact_mod_cast this
  have he_hi : ∀ s, θx < xR s → eR s = μR s := fun s hs => by
    simp only [eR, μR]
    exact_mod_cast h1 s (by simp only [θx, xR, toR_apply] at hs; exact_mod_cast (neg_lt.1 hs))
  have he_lo : ∀ s, xR s < θx → eR s = 0 := fun s hs => by
    simp only [eR]
    exact_mod_cast h2 s (by simp only [θx, xR, toR_apply] at hs; exact_mod_cast (lt_neg.1 hs))
  have hval : (l1Value μ ρ x : ℝ) =
      ∑ s, μR s * xR s + tR * xR smin - ∑ s, eR s * xR s := by
    simp [l1Value, ← ht, hvmin, μR, eR, xR, tR, e]
  have htρ : 2 * tR ≤ ρ := by
    simp only [tR, ht]; push_cast
    linarith [min_le_left ((ρ : ℝ) / 2) 1]
  set δ0 : Fin n → ℝ := fun s => μR s - eR s + if s = smin then tR else 0
  refine ⟨δ0, ⟨⟨fun s => ?_, ?_⟩, ?_⟩, ?_, fun δ hδ hρδ => ?_⟩
  · have := heR s
    have : 0 ≤ (if s = smin then tR else 0) := by split_ifs <;> simp [tR, ht0]
    simp only [δ0]; linarith
  · simp only [δ0, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hμsum,
      hesumR]; ring
  · calc ∑ s, |δ0 s - μ s| = ∑ s, |(if s = smin then tR else 0) - eR s| :=
          sum_congr rfl fun s _ => by simp only [δ0, μR]; ring_nf
      _ ≤ ∑ s, ((if s = smin then tR else 0) + eR s) := sum_le_sum fun s _ => by
          have := (heR s).1
          have : 0 ≤ (if s = smin then tR else 0) := by split_ifs <;> simp [tR, ht0]
          rw [abs_sub_le_iff]; constructor <;> linarith
      _ = 2 * tR := by rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), hesumR]; ring
      _ ≤ ρ := htρ
  · rw [hval]
    simp only [ex, δ0, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    ring
  · -- lower bound
    set d : Fin n → ℝ := fun s => δ s - μR s
    set dp : Fin n → ℝ := fun s => max (d s) 0
    set dn : Fin n → ℝ := fun s => max (-d s) 0
    have hdd : ∀ s, d s = dp s - dn s := fun s => (max_zero_sub_max_neg_zero_eq_self (d s)).symm
    have habs : ∀ s, |d s| = dp s + dn s := fun s =>
      (max_zero_add_max_neg_zero_eq_abs_self (d s)).symm
    have hdsum : ∑ s, d s = 0 := by
      simp only [d, sum_sub_distrib, hδ.2, hμsum, sub_self]
    have hPeq : ∑ s, dp s = ∑ s, dn s := by
      have := hdsum; rw [sum_congr rfl fun s _ => hdd s, sum_sub_distrib] at this; linarith
    set P := ∑ s, dn s
    have hP2 : 2 * P ≤ ρ := by
      have : ∑ s, |d s| = 2 * P := by rw [sum_congr rfl fun s _ => habs s, sum_add_distrib, hPeq]; ring
      rw [← this]; exact hρδ
    have hdnμ : ∀ s, dn s ≤ μR s := fun s => max_le (by simp only [d]; linarith [hδ.1 s]) (hμR s)
    have hdn0 : ∀ s, 0 ≤ dn s := fun s => le_max_right _ _
    have hdp0 : ∀ s, 0 ≤ dp s := fun s => le_max_right _ _
    have hP1 : P ≤ 1 := hμsum ▸ sum_le_sum fun s _ => hdnμ s
    have hPt : P ≤ tR := by
      simp only [tR, ht]; push_cast
      exact le_min (by linarith) hP1
    have hA1 : P * xR smin ≤ ∑ s, dp s * xR s := by
      rw [← hPeq, sum_mul]
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hdp0 s)
      simp only [xR, toR_apply]
      exact_mod_cast hxmin s
    have hA2 : ∑ s, dn s * (xR s - θx) ≤ ∑ s, eR s * (xR s - θx) := sum_le_sum fun s _ => by
      rcases lt_trichotomy (xR s) θx with h | h | h
      · rw [he_lo s h, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hdn0 s) (by linarith)
      · simp [h]
      · rw [he_hi s h]; exact mul_le_mul_of_nonneg_right (hdnμ s) (by linarith)
    have hsplit1 : ∑ s, dn s * (xR s - θx) = ∑ s, dn s * xR s - P * θx := by
      rw [sum_mul]; rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
    have hsplit2 : ∑ s, eR s * (xR s - θx) = ∑ s, eR s * xR s - tR * θx := by
      rw [← hesumR, sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
    have hδx : ex δ xR = ∑ s, μR s * xR s + ∑ s, dp s * xR s - ∑ s, dn s * xR s := by
      simp only [ex, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by
        have h' := hdd s; simp only [d] at h'
        have h'' : δ s = μR s + dp s - dn s := by linarith
        rw [h'']; ring
    have hδ0x : ex δ0 xR = ∑ s, μR s * xR s + tR * xR smin - ∑ s, eR s * xR s := by
      simp only [ex, δ0, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul,
        sum_ite_eq', mem_univ, if_true]
      ring
    rw [hδx, hδ0x]
    nlinarith [mul_nonneg (sub_nonneg.2 hPt) (sub_nonneg.2 hθx)]

namespace L1Data

variable (D : L1Data n m)

/-- Validity: nonnegative rewards, `μ` distributions, `ρ ≥ 0`. -/
def Valid : Prop :=
  (∀ s, 0 ≤ D.r s) ∧ ∀ s a, (∀ t, 0 ≤ D.mu s a t) ∧ ∑ t, D.mu s a t = 1 ∧ 0 ≤ D.rho s a

/-- The exact `L₁` oracle. -/
def oracle : RatOracle n m := ⟨D.r, fun x s a => l1Value (D.mu s a) (D.rho s a) x⟩

/-- The `L₁` ball as a set of real vectors. -/
def Pset (s : Fin n) (a : Fin m) : Set (Fin n → ℝ) :=
  {δ | IsDist δ ∧ δ ∈ {δ : Fin n → ℝ | ∑ t, |δ t - D.mu s a t| ≤ D.rho s a}}

variable {D}

/-- The robust MDP of an `L₁` model. -/
noncomputable def toRMDP (h : D.Valid) : RMDP (Fin n) (Fin m) where
  P := D.Pset
  r s := D.r s
  r_nonneg s := by exact_mod_cast h.1 s
  P_dist _ _ _ hδ := hδ.1
  P_nonempty s a := by
    obtain ⟨δ0, hδ0, -⟩ := l1Value_spec (D.mu s a) (D.rho s a) (h.2 s a).1 (h.2 s a).2.1
      (h.2 s a).2.2 (fun _ => 0)
    exact ⟨δ0, hδ0.1, hδ0.2⟩
  P_compact s a := isCompact_dist (isClosed_le
    (continuous_finsetSum _ fun t _ => ((continuous_apply t).sub continuous_const).abs)
    continuous_const)

/-- **The `L₁` oracle is correct.** -/
theorem correct [NeZero m] (h : D.Valid) : D.oracle.Correct (D.toRMDP h) := by
  refine ⟨fun s => rfl, fun x s a => ?_⟩
  obtain ⟨δ0, hδ0, hval, hmin⟩ := l1Value_spec (D.mu s a) (D.rho s a) (h.2 s a).1 (h.2 s a).2.1
    (h.2 s a).2.2 x
  rw [q_eq_of_min (D.toRMDP h) _ s a δ0 ⟨hδ0.1, hδ0.2⟩ fun δ hδ => hmin δ hδ.1 hδ.2, hval]
  rfl

end L1Data

end Exec

end RobustVI
