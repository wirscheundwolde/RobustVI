import RobustVI.Impl.Core

/-!
# Deciding finiteness of the value, without Mathlib

`Oracle.finCheck aff` decides whether the value is finite, using only oracle calls on 0/1
vectors (for any uncertainty set). It is a Büchi-style nested fixpoint:

* Keep a candidate set `C` (initially all states).
* An action is *safe* at `s` if all its distributions stay in `C`: `1 ≤ q_{1_C}(s, α)`.
* Compute the states of `C` from which the player, using safe actions, reaches a positive-reward
  state of `C` with positive probability (a worklist attractor, as in `sweepFast`; hitting is
  `0 < q_c(s, α)` by Theorem 4.1).
* Remove the other states of `C` and the states without a safe action, and repeat.

If `C` becomes empty the value is finite; otherwise it is infinite on `C`. The removal stages and
the attractor ranks are the certificates of `RobustVI.Finite`; `Impl/FinRefine.lean` proves the
answer correct.
-/

namespace RobustVI.Impl.Oracle

variable {n m : Nat} (O : Oracle n m)

/-- The 0/1 indicator of `C`. -/
def ind01 (C : Vector Bool n) : Vector Rat n := Vector.ofFn fun s => if C[s] then 1 else 0

/-- `safe[s][a]`: all distributions of `(s, a)` stay in `C`. -/
def safeTab (C : Vector Bool n) : Vector (Vector Bool m) n :=
  let c := ind01 C
  Vector.ofFn fun s => Vector.ofFn fun a => decide (1 ≤ O.calq c s a)

/-- The worklist attractor. `c[s] = 0` marks states not (yet) attracted; an attracted state gets
the rank `cnt`. Returns the final `c` and ranks. -/
def attract (aff : Array (List (Fin n × Fin m))) (safe : Vector (Vector Bool m) n) :
    Nat → List (Fin n × Fin m) → Vector Rat n → Vector Nat n → Nat →
      Option (Vector Rat n × Vector Nat n)
  | 0, _, _, _, _ => none
  | _ + 1, [], c, rk, _ => some (c, rk)
  | k + 1, (s, a) :: rest, c, rk, cnt =>
    if c[s] = 0 ∧ safe[s][a] = true ∧ 0 < O.calq c s a then
      let c' := c.set s.val 1 s.isLt
      attract aff safe k
        (((aff[s.val]?).getD []).filter (fun p => decide (c'[p.1] = 0 ∧ safe[p.1][p.2] = true))
          ++ rest) c' (rk.set s.val cnt s.isLt) (cnt + 1)
    else attract aff safe k rest c rk cnt

/-- `∑_s |aff[s]|`. -/
def affSize (aff : Array (List (Fin n × Fin m))) : Nat :=
  (List.finRange n).foldr (fun s acc => ((aff[s.val]?).getD []).length + acc) 0

/-- Initial attractor state for candidate set `C` and positive-reward states `pos`. -/
def attrInit (pos C : Vector Bool n) : Vector Rat n :=
  Vector.ofFn fun s => if C[s] = true ∧ pos[s] = false then 0 else 1

/-- Initial worklist: the safe pairs of non-target states of `C`. -/
def attrPend (pos C : Vector Bool n) (safe : Vector (Vector Bool m) n) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun s =>
    if C[s] = true ∧ pos[s] = false then
      ((List.finRange m).filter fun a => safe[s][a]).map fun a => (s, a)
    else []

/-- Propagate removals: `cr[s] = 1` marks the current candidate set, `fl` the actions not yet
known to be unsafe. When `(s, α)` turns out unsafe and `s` has no other candidate action, `s` is
removed with the next stage number, and the pairs it affects are queued. -/
def closure (aff : Array (List (Fin n × Fin m))) :
    Nat → List (Fin n × Fin m) → Vector Rat n → Vector (Vector Bool m) n → Vector Nat n → Nat →
      Option (Vector Rat n × Vector Nat n × Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, [], cr, _, st, cnt => some (cr, st, cnt)
  | f + 1, (s, a) :: rest, cr, fl, st, cnt =>
    if cr[s] ≠ 0 ∧ fl[s][a] = true ∧ ¬ 1 ≤ O.calq cr s a then
      let fl' := fl.set s.val (fl[s].set a.val false a.isLt) s.isLt
      if (List.finRange m).any (fun b => fl'[s][b]) then closure aff f rest cr fl' st cnt
      else
        let cr' := cr.set s.val 0 s.isLt
        closure aff f
          (((aff[s.val]?).getD []).filter (fun p => decide (cr'[p.1] ≠ 0 ∧ fl'[p.1][p.2] = true))
            ++ rest) cr' fl' (st.set s.val cnt s.isLt) (cnt + 1)
    else closure aff f rest cr fl st cnt

/-- The outer loop. Returns the final candidate set, removal stages and attractor ranks. -/
def finLoop (aff : Array (List (Fin n × Fin m))) (pos : Vector Bool n) :
    Nat → Vector Bool n → Vector Nat n → Nat →
      Option (Vector Bool n × Vector Nat n × Vector Nat n)
  | 0, _, _, _ => none
  | f + 1, C, stage, k =>
    let safe := O.safeTab C
    let pend := attrPend pos C safe
    match O.attract aff safe (pend.length + affSize aff + 1) pend (attrInit pos C)
        (Vector.replicate n 0) 1 with
    | none => none
    | some (c, rk) =>
      -- remove the states not attracted or without a safe action (stage `k`) ...
      let C1 := Vector.ofFn fun s =>
        C[s] && decide (c[s] ≠ 0) && (List.finRange m).any fun a => safe[s][a]
      let st1 := Vector.ofFn fun s => if C[s] && !C1[s] then k else stage[s]
      -- ... and propagate: states left without a safe action (stages `k + 1, ...`)
      let pend1 := (List.finRange n).flatMap fun t =>
        if C[t] && !C1[t] then
          ((aff[t.val]?).getD []).filter fun p => C1[p.1] && safe[p.1][p.2]
        else []
      match O.closure aff (pend1.length + affSize aff + 1) pend1 (ind01 C1) safe st1 (k + 1) with
      | none => none
      | some (cr, st2, k2) =>
        let C' := Vector.ofFn fun s => decide (cr[s] ≠ 0)
        if C' = C then some (C, stage, rk)
        else finLoop aff pos f C' st2 k2

/-- Positive-reward states. -/
def posStates : Vector Bool n := Vector.ofFn fun s => decide (0 < O.rq[s])

/-- Run the decision procedure: final set, stages, ranks. -/
def finRun (aff : Array (List (Fin n × Fin m))) :
    Option (Vector Bool n × Vector Nat n × Vector Nat n) :=
  O.finLoop aff O.posStates (n + 1) (Vector.replicate n true) (Vector.replicate n 0) 0

/-- **Is the value finite?** (`none` does not happen; see `finCheck_isSome`.) -/
def finCheck (aff : Array (List (Fin n × Fin m))) : Option Bool :=
  (O.finRun aff).map fun r => r.1.all (· == false)

end RobustVI.Impl.Oracle
