import RobustVI.Impl.Core

/-!
# Reading interval MDPs in Storm's DRN format

A small parser for the explicit DRN format with `double-interval` values, as used in Storm's
test files (`resources/examples/testfiles/imdp`). Supported: state rewards (`state 3 [1] ...`),
labels, and transitions `t : [lo, hi]` with decimal bounds. Decimals are read exactly as
rationals.

The parser and the encodings of objectives below are not verified. What is verified is ERVI on the
resulting `IntervalData`: if `IntervalData.valid` holds, `IntervalData.ervi_sound_of_valid`
applies.

Objectives (player maximizes, nature minimizes):
* `reach`: `Pmax=? [F label]`. Label states get reward 1 and move to a fresh absorbing sink.
* `reward`: `Rmax=? [F label]`. Label states are made absorbing with reward 0; other states keep
  their reward. Action rewards must be 0.
-/

namespace RobustVI.Impl.Drn

/-- One state of the file. -/
structure St where
  /-- State reward (0 if absent). -/
  reward : Rat := 0
  /-- Labels. -/
  labels : List String := []
  /-- Per action: transitions `(target, lo, hi)`. -/
  actions : Array (Array (Nat × Rat × Rat)) := #[]
  /-- Is some action reward nonzero? -/
  actReward : Bool := false
deriving Inhabited

/-- Drop characters satisfying `p` at both ends. -/
def stripBy (p : Char → Bool) (s : String) : String :=
  String.ofList ((s.toList.dropWhile p).reverse.dropWhile p).reverse

/-- Drop surrounding whitespace. -/
def strip (s : String) : String := stripBy Char.isWhitespace s

/-- Parse a nonnegative decimal such as `0.97` or `1` exactly. -/
def parseRat (s : String) : Option Rat :=
  match (strip s).splitOn "." with
  | [a] => a.toNat?.map fun i => (i : Rat)
  | [a, b] => do
    let ia ← (if a.isEmpty then some 0 else a.toNat?)
    let fb ← b.toNat?
    return (ia : Rat) + (fb : Rat) / ((10 ^ b.length : Nat) : Rat)
  | _ => none

/-- The contents of the brackets in `[x]`, `[x, y]`. -/
def inBrackets (s : String) : String :=
  stripBy (fun c => c == '[' || c == ']' || c.isWhitespace) s

/-- Parse a reward annotation `[r]`. -/
def parseReward (s : String) : Except String Rat :=
  match parseRat (inBrackets s) with
  | some r => .ok r
  | none => .error s!"cannot parse reward {s}"

/-- Parse the `@model` section. -/
def parseModel (lines : List String) : Except String (Array St) := do
  let mut sts : Array St := #[]
  for raw in lines do
    let line := strip raw
    if line.isEmpty || line.startsWith "//" then continue
    let toks := ((line.map fun c => if c == '\t' then ' ' else c).splitOn " ").filter (· ≠ "")
    match toks with
    | "state" :: idx :: rest =>
      let some i := idx.toNat? | throw s!"bad state line: {line}"
      if i ≠ sts.size then throw s!"states must be listed in order: {line}"
      let mut st : St := {}
      let mut rest := rest
      if let r :: rest' := rest then
        if r.startsWith "[" then
          st := { st with reward := ← parseReward r }
          rest := rest'
      st := { st with labels := rest }
      sts := sts.push st
    | "action" :: _ :: rest =>
      let some st := sts.back? | throw "action before state"
      let mut st := st
      if let r :: _ := rest then
        if r.startsWith "[" then
          if (← parseReward r) ≠ 0 then st := { st with actReward := true }
      st := { st with actions := st.actions.push #[] }
      sts := sts.pop.push st
    | _ =>
      match line.splitOn ":" with
      | [tgt, iv] =>
        let some t := (strip tgt).toNat? | throw s!"bad transition: {line}"
        let (lo, hi) ← match (inBrackets iv).splitOn "," with
          | [a, b] => match parseRat a, parseRat b with
            | some a, some b => pure (a, b)
            | _, _ => throw s!"bad interval: {line}"
          | [a] => match parseRat a with
            | some a => pure (a, a)
            | none => throw s!"bad probability: {line}"
          | _ => throw s!"bad interval: {line}"
        let some st := sts.back? | throw "transition before state"
        let some acts := st.actions.back? | throw "transition before action"
        let st := { st with actions := st.actions.pop.push (acts.push (t, lo, hi)) }
        sts := sts.pop.push st
      | _ => throw s!"cannot parse line: {line}"
  return sts

/-- Parse a whole file: everything after `@model`. -/
def parse (content : String) : Except String (Array St) := do
  let lines := content.splitOn "\n"
  let rest := (lines.dropWhile fun l => strip l ≠ "@model").drop 1
  if rest.isEmpty then throw "no @model section"
  parseModel rest

/-- A parsed model: interval data with `k + 1` actions and its initial state. -/
structure Model where
  /-- Number of states. -/
  n : Nat
  /-- Number of actions minus one. -/
  k : Nat
  /-- The interval data. -/
  data : IntervalData n (k + 1)
  /-- The initial state. -/
  init : Fin n

/-- The objective. -/
inductive Objective
  /-- `Pmax=? [F label]`. -/
  | reach (label : String)
  /-- `Rmax=? [F label]` with state rewards. -/
  | reward (label : String)

/-- Build dense interval data. `trans s a` lists `(target, lo, hi)`; missing actions repeat action 0. -/
def build (n : Nat) (rew : Array Rat) (trans : Array (Array (Array (Nat × Rat × Rat)))) :
    Except String ((k : Nat) × IntervalData n (k + 1)) := do
  let k := (trans.foldl (fun acc a => max acc a.size) 1) - 1
  let dense (sel : Rat × Rat → Rat) : Array (Array (Array Rat)) :=
    trans.map fun acts => (Array.range (k + 1)).map fun a =>
      let tr := acts[a]?.getD (acts[0]?.getD #[])
      tr.foldl (fun row (t, lo, hi) => if t < n then row.modify t (· + sel (lo, hi)) else row)
        (Array.replicate n 0)
  let lo := dense (·.1)
  let hi := dense (·.2)
  if trans.size ≠ n || rew.size ≠ n then throw "internal size mismatch"
  return ⟨k, { r := fun s => rew[s.val]!
               lo := fun s a t => (lo[s.val]!)[a.val]![t.val]!
               hi := fun s a t => (hi[s.val]!)[a.val]![t.val]! }⟩

/-- Encode the objective. -/
def encode (sts : Array St) (obj : Objective) : Except String Model := do
  let some init := sts.findIdx? (fun st => st.labels.contains "init") | throw "no initial state"
  let label := match obj with | .reach l => l | .reward l => l
  if !(sts.any fun st => st.labels.contains label) then throw s!"no state has label {label}"
  for st in sts do
    if st.actions.isEmpty then throw "a state has no actions"
  match obj with
  | .reach _ =>
    -- states `0..N-1` plus the sink `N`
    let N := sts.size
    let rew := (sts.map fun st => if st.labels.contains label then (1 : Rat) else 0).push 0
    let trans := (sts.map fun st =>
      if st.labels.contains label then #[#[(N, (1 : Rat), (1 : Rat))]] else st.actions).push
        #[#[(N, 1, 1)]]
    let ⟨k, D⟩ ← build (N + 1) rew trans
    if h : init < N + 1 then return ⟨N + 1, k, D, ⟨init, h⟩⟩ else throw "bad initial state"
  | .reward _ =>
    if sts.any (·.actReward) then throw "action rewards are not supported"
    let N := sts.size
    let rew := sts.map fun st => if st.labels.contains label then (0 : Rat) else st.reward
    let trans := (sts.mapIdx fun i st =>
      if st.labels.contains label then #[#[(i, (1 : Rat), (1 : Rat))]] else st.actions)
    let ⟨k, D⟩ ← build N rew trans
    if h : init < N then return ⟨N, k, D, ⟨init, h⟩⟩ else throw "bad initial state"

end RobustVI.Impl.Drn
