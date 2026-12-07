import RobustVI.Impl.Drn
import RobustVI.Impl.FinCore

/-!
# Examples (`lake exe ervi`)

The robust MDP of Fig. 1: states `s₀, s₁, s₂`, rewards `(0, 1, 0)`, actions `α₀, α₁`.
At `s₀`, `α₀` is a self-loop and `α₁` goes to `s₁` with probability `p` and stays at `s₀`
otherwise; `s₁` moves to `s₂`, which is absorbing. Its value is `V = (1, 1, 0)`.

We also run a chain of `N` states to see how the implementation scales.
-/

namespace RobustVI.Impl

/-- Point mass at `t`. -/
def dirac {n : Nat} (t : Fin n) : Fin n → Rat := fun u => if u = t then 1 else 0

/-- Fig. 1 with interval uncertainty `p ∈ [1/2, 1]`. -/
def fig1Interval : IntervalData 3 2 where
  r := fun s => if s.val = 1 then 1 else 0
  lo s a := if s.val = 0 ∧ a.val = 1 then (fun t => if t.val = 1 then 1 / 2 else 0)
    else if s.val = 0 then dirac 0 else dirac 2
  hi s a := if s.val = 0 ∧ a.val = 1 then (fun t => if t.val = 2 then 0 else if t.val = 0 then 1 / 2 else 1)
    else if s.val = 0 then dirac 0 else dirac 2

/-- Nominal distributions of Fig. 1 with `p = 3/4`. -/
def fig1Mu (s : Fin 3) (a : Fin 2) : Fin 3 → Rat :=
  if s.val = 0 ∧ a.val = 1 then (fun t => if t.val = 0 then 1 / 4 else if t.val = 1 then 3 / 4 else 0)
  else if s.val = 0 then dirac 0 else dirac 2

/-- Fig. 1 with `L∞` uncertainty around `p = 3/4`, radius `1/4`. -/
def fig1Linf : LinfData 3 2 where
  r := fun s => if s.val = 1 then 1 else 0
  mu := fig1Mu
  rho s a := if s.val = 0 ∧ a.val = 1 then 1 / 4 else 0

/-- Fig. 1 with `L₁` uncertainty around `p = 3/4`, radius `1/2`. -/
def fig1L1 : L1Data 3 2 where
  r := fun s => if s.val = 1 then 1 else 0
  mu := fig1Mu
  rho s a := if s.val = 0 ∧ a.val = 1 then 1 / 2 else 0

/-- A chain `0 → 1 → ⋯ → N-1`: reward 1 at state `N-2`, which moves to the absorbing state `N-1`.
At the other states, action 0 is a self-loop (a zero-reward end component) and action 1 moves
forward with probability in `[1/2, 1]`, staying otherwise. Value: 1, except 0 at `N-1`. -/
def chain (N : Nat) : IntervalData N 2 where
  r s := if s.val + 2 = N then 1 else 0
  lo s a t := if s.val + 2 ≥ N then (if t.val + 1 = N then 1 else 0)
    else if a.val = 0 then (if t = s then 1 else 0)
    else if t.val = s.val + 1 then 1 / 2 else 0
  hi s a t := if s.val + 2 ≥ N then (if t.val + 1 = N then 1 else 0)
    else if a.val = 0 then (if t = s then 1 else 0)
    else if t.val = s.val + 1 then 1 else if t = s then 1 / 2 else 0

/-- Print a run of ERVI. -/
def report {n m : Nat} [NeZero m] (name : String) (O : Oracle n m) (ε : Rat) (fuel : Nat) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  match O.ervi ε fuel with
  | none => IO.println s!"{name}: out of fuel"
  | some (L, U) =>
    let t1 ← IO.monoMsNow
    if n ≤ 10 then IO.println s!"{name}: ({t1 - t0} ms)\n  L = {L.toList}\n  U = {U.toList}"
    else
      let f (v : Vector Rat n) := (v.toList.map fun (q : Rat) => toString q).take 3
      IO.println s!"{name}: ({t1 - t0} ms)\n  L = {f L} ...\n  U = {f U} ..."
  (← IO.getStdout).flush

/-- A nonnegative rational as a decimal with 6 digits (rounded down). -/
def fmt (q : Rat) : String :=
  let x := (q * 1000000).floor
  let ip := x / 1000000
  let fp := (x % 1000000).toNat
  let fs := toString fp
  s!"{ip}." ++ "".pushn '0' (6 - fs.length) ++ fs

/-- Run ERVI on a DRN file. -/
def runFile (path : String) (obj : Drn.Objective) (ε : Rat) : IO Unit := do
  let content ← IO.FS.readFile path
  let sts ← IO.ofExcept ((Drn.parse content).mapError IO.userError)
  let M ← IO.ofExcept ((Drn.encode sts obj).mapError IO.userError)
  IO.println s!"{path}: {M.n} states, {M.k + 1} actions, valid = {M.data.valid}"
  (← IO.getStdout).flush
  let tf ← IO.monoMsNow
  let aff := M.data.aff
  let fin := M.data.oracle.finCheck aff
  let tf' ← IO.monoMsNow
  IO.println s!"  value finite: {fin}  ({tf' - tf} ms, verified check incl. index)"
  (← IO.getStdout).flush
  if fin != some true then
    IO.println "  the value is infinite; ERVI is not run"
    return
  let t0 ← IO.monoMsNow
  match M.data.ervi ε 100000 with
  | none => IO.println "out of fuel"
  | some (L, U) =>
    let t1 ← IO.monoMsNow
    IO.println s!"  initial state: {fmt L[M.init]} ≤ V ≤ {fmt U[M.init]}  ({t1 - t0} ms)"
    IO.println s!"  exact: L = {L[M.init]}, U = {U[M.init]}"

/-- The built-in examples. -/
def examples : IO Unit := do
  IO.println s!"B(4,2,1) = {(fig1Interval.oracle.bellman #v[4, 2, 1]).toList}"
  IO.println s!"A(4,2,1) = {(fig1Interval.oracle.sound #v[4, 2, 1]).toList}"
  report "Fig. 1, interval" fig1Interval.oracle (1 / 100) 1000
  report "Fig. 1, L∞" fig1Linf.oracle (1 / 100) 1000
  report "Fig. 1, L₁" fig1L1.oracle (1 / 100) 1000
  for N in [4, 6, 8, 10, 20] do
    report s!"chain {N}, interval" (chain N).oracle (1 / 100) 100000

end RobustVI.Impl

open RobustVI.Impl in
/-- `ervi` runs the built-in examples; `ervi FILE.drn (reach|reward) LABEL [1/ε]` runs a DRN file. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => examples
  | path :: kind :: label :: rest =>
    let obj ← match kind with
      | "reach" => pure (Drn.Objective.reach label)
      | "reward" => pure (Drn.Objective.reward label)
      | _ => throw (IO.userError "objective must be reach or reward")
    let d := (rest.head?.bind String.toNat?).getD 10000
    runFile path obj (1 / (d : Rat))
  | _ => IO.println "usage: ervi [FILE.drn (reach|reward) LABEL [1/eps]]"
