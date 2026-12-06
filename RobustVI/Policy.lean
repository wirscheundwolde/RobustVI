import RobustVI.Basic

/-!
# The policy-based value (Def. 2.3) and attainment of optimal policies (Theorem A.1)

Nature plays memoryless policies `π_N : S → Act → Δ(S)` with `π_N(s, α) ∈ 𝒫(s, α)`. The player
plays deterministic Markov policies `σ : ℕ → S → Act` (the action at time `t` is `σ t s`);
memoryless policies are the constant ones.

The expected reward of the first `n` steps is defined by the usual backward recursion, and the
expected total reward is its supremum over `n` in `EReal` (rewards are nonnegative).

Main results:
* `policyValue_eq_V`: `sup_σ inf_{π_N} 𝔼[TR] = V = sup_n ℬⁿ(0)`, i.e. the value of Def. 2.3
  (over Markov player policies) agrees with the value used in the rest of the development.
* `memorylessValue_le_V`: restricting the player to memoryless policies gives at most `V`.
  The reverse inequality is the sufficiency of memoryless policies, which the paper cites.
* `nature_optimal` (Theorem A.1, nature's part): nature has an optimal memoryless policy.
-/

open Finset

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RobustVI

variable {S Act : Type*} [Fintype S] [Fintype Act] [Nonempty Act]

namespace RMDP

variable (M : RMDP S Act)

/-- Memoryless policies for nature. -/
def NaturePolicy : Type _ := {π : S → Act → S → ℝ // ∀ s a, π s a ∈ M.P s a}

/-- Deterministic Markov policies for the player. -/
abbrev MarkovPolicy (S Act : Type*) : Type _ := ℕ → S → Act

variable {M}

/-- Expected reward of `n` steps, starting at time `t`. -/
def stepReward (σ : MarkovPolicy S Act) (πN : M.NaturePolicy) : ℕ → ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, t => fun s => M.r s + ex (πN.1 s (σ t s)) (stepReward σ πN n (t + 1))

/-- Expected total reward `𝔼[TR]` from state `s`. -/
def totalReward (σ : MarkovPolicy S Act) (πN : M.NaturePolicy) (s : S) : EReal :=
  ⨆ n, (stepReward σ πN n 0 s : EReal)

variable (M)

/-- The value of Def. 2.3, over Markov player policies. -/
def policyValue (s : S) : EReal :=
  ⨆ σ : MarkovPolicy S Act, ⨅ πN : M.NaturePolicy, totalReward σ πN s

/-- The value of Def. 2.3 with memoryless player policies. -/
def memorylessValue (s : S) : EReal :=
  ⨆ πP : S → Act, ⨅ πN : M.NaturePolicy, totalReward (fun _ => πP) πN s

/-- Nature's policy that is greedy against `V`: it attains `q_V(s, α)` (uses compactness). -/
def natureOpt : M.NaturePolicy :=
  ⟨fun s a => Classical.choose (M.exists_min M.V s a),
    fun s a => (Classical.choose_spec (M.exists_min M.V s a)).1⟩

variable {M}

lemma natureOpt_ex (s : S) (a : Act) : ex ((natureOpt M).1 s a) M.V = M.q M.V s a :=
  (Classical.choose_spec (M.exists_min M.V s a)).2.1

/-- Against `natureOpt`, no player policy collects more than `V` in any number of steps. -/
lemma stepReward_natureOpt_le (hV : M.FiniteValue) (σ : MarkovPolicy S Act) :
    ∀ n t, stepReward σ (natureOpt M) n t ≤ M.V := by
  intro n
  induction n with
  | zero => intro t; exact V_nonneg hV
  | succ n ih =>
    intro t s
    have hd := M.P_dist s (σ t s) _ ((natureOpt M).2 s (σ t s))
    calc stepReward σ (natureOpt M) (n + 1) t s
        = M.r s + ex ((natureOpt M).1 s (σ t s)) (stepReward σ (natureOpt M) n (t + 1)) := rfl
      _ ≤ M.r s + ex ((natureOpt M).1 s (σ t s)) M.V := by
          gcongr; exact ex_mono hd (ih (t + 1))
      _ = M.r s + M.q M.V s (σ t s) := by rw [natureOpt_ex]
      _ ≤ M.B M.V s := M.q_le_B _ s _
      _ = M.V s := by rw [B_V hV]

lemma totalReward_natureOpt_le (hV : M.FiniteValue) (σ : MarkovPolicy S Act) (s : S) :
    totalReward σ (natureOpt M) s ≤ M.V s :=
  iSup_le fun n => EReal.coe_le_coe_iff.2 (stepReward_natureOpt_le hV σ n 0 s)

/-- The greedy action for `x`. -/
def greedy (x : S → ℝ) (s : S) : Act :=
  Classical.choose (M.exists_B_eq x s)

lemma greedy_spec (x : S → ℝ) (s : S) : M.B x s = M.r s + M.q x s (greedy (M := M) x s) :=
  Classical.choose_spec (M.exists_B_eq x s)

variable (M) in
/-- The Markov policy that plays greedily for `ℬ^{N-1-t}(0)` at time `t`. -/
def greedyN (N : ℕ) : MarkovPolicy S Act := fun t => greedy (M := M) (M.B^[N - 1 - t] 0)

/-- Against any nature policy, the greedy Markov policy collects at least `ℬᴺ(0)`. -/
lemma stepReward_greedyN_ge (N : ℕ) (πN : M.NaturePolicy) :
    ∀ k t, t + k = N → M.B^[k] 0 ≤ stepReward (greedyN M N) πN k t := by
  intro k
  induction k with
  | zero => intro _ _; exact le_rfl
  | succ k ih =>
    intro t htk s
    have hk : N - 1 - t = k := by omega
    set a := greedyN M N t s
    have hd := M.P_dist s a _ (πN.2 s a)
    have ha : M.B (M.B^[k] 0) s = M.r s + M.q (M.B^[k] 0) s a := by
      simp only [a, greedyN, hk]; exact greedy_spec _ s
    rw [Function.iterate_succ_apply', ha]
    show M.r s + M.q (M.B^[k] 0) s a ≤ M.r s + ex (πN.1 s a) (stepReward (greedyN M N) πN k (t + 1))
    gcongr
    exact (M.q_le (πN.2 s a)).trans (ex_mono hd (ih (t + 1) (by omega)))

/-- **Def. 2.3 agrees with `V`.** The robust game value over Markov player policies and
memoryless nature policies equals `sup_n ℬⁿ(0)`. -/
theorem policyValue_eq_V (hV : M.FiniteValue) (s : S) : M.policyValue s = M.V s := by
  have hle : M.policyValue s ≤ M.V s :=
    iSup_le fun σ => (iInf_le _ (natureOpt M)).trans (totalReward_natureOpt_le hV σ s)
  have hge : ∀ N, ((M.B^[N] 0) s : EReal) ≤ M.policyValue s := fun N =>
    le_iSup_of_le (greedyN M N) <| le_iInf fun πN => le_iSup_of_le N <|
      EReal.coe_le_coe_iff.2 (stepReward_greedyN_ge N πN N 0 (zero_add N) s)
  refine le_antisymm hle ?_
  have hbot : M.policyValue s ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hge 0)
  have htop : M.policyValue s ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
  exact ciSup_le fun N => by
    have := hge N
    rwa [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at this

/-- With memoryless player policies the value is at most `V`. -/
theorem memorylessValue_le_V (hV : M.FiniteValue) (s : S) : M.memorylessValue s ≤ M.V s :=
  iSup_le fun _ => (iInf_le _ (natureOpt M)).trans (totalReward_natureOpt_le hV _ s)

/-- **Theorem A.1 (nature).** The memoryless nature policy `natureOpt` is optimal: the player's
best response against it achieves exactly the value. -/
theorem nature_optimal (hV : M.FiniteValue) (s : S) :
    ⨆ σ : MarkovPolicy S Act, totalReward σ (natureOpt M) s = M.policyValue s := by
  rw [policyValue_eq_V hV]
  refine le_antisymm (iSup_le fun σ => totalReward_natureOpt_le hV σ s) ?_
  rw [← policyValue_eq_V hV]
  exact iSup_mono fun σ => iInf_le _ _

end RMDP

end RobustVI
