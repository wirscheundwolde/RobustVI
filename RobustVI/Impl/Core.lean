/-!
# A fast implementation of ERVI over `Rat`, without Mathlib

This file imports only core Lean, so it compiles to a native executable (`lake exe ervi`).
Vectors are `Vector Rat n`; the continuation values `q_x(s, α)` are tabulated once per
operator application as a `Vector (Vector Rat m) n`.

The algorithms here are proved to agree with the specification in `RobustVI.Exec.Generic`
(see `RobustVI.Impl.Refine`), so the soundness and termination theorems proved there hold
for this code.
-/

namespace RobustVI.Impl

/-- `∑ i, f i`. -/
def vsum (n : Nat) (f : Fin n → Rat) : Rat := Fin.foldl n (fun acc i => acc + f i) 0

/-- `max_a f a`. -/
def vmax {m : Nat} [NeZero m] (f : Fin m → Rat) : Rat :=
  Fin.foldl m (fun acc a => max acc (f a)) (f 0)

/-- Rewards and an oracle for `q_x(s, α) = inf_{δ ∈ 𝒫(s, α)} ∑_t δ(t) x(t)`. -/
structure Oracle (n m : Nat) where
  /-- State rewards. -/
  rq : Vector Rat n
  /-- Continuation values. -/
  calq : Vector Rat n → Fin n → Fin m → Rat

/-- A tabulated `q_x`. -/
abbrev Table (n m : Nat) := Vector (Vector Rat m) n

namespace Oracle

variable {n m : Nat} [NeZero m] (O : Oracle n m)

/-- Tabulate `q_x`. -/
def table (x : Vector Rat n) : Table n m := Vector.ofFn fun s => Vector.ofFn (O.calq x s)

/-- The robust Bellman operator `ℬ`. -/
def bellman (x : Vector Rat n) : Vector Rat n :=
  let q := O.table x
  Vector.ofFn fun s => O.rq[s] + vmax fun (a : Fin m) => q[s][a]

/-- The indicator of the complement of `T`. -/
def indic (T : Vector Bool n) : Vector Rat n := Vector.ofFn fun s => if T[s] then 0 else 1

/-- Does `s` `λ`-escape the set with complement-indicator `c` (Theorem 4.1)? -/
def esc (q : Table n m) (lam : Rat) (c : Vector Rat n) (s : Fin n) : Bool :=
  decide (∃ a : Fin m, lam ≤ q[s][a] ∧ 0 < O.calq c s a)

/-- Lines 7–8 of Algorithm 1: promote the least escaping state of `T` until none escapes. -/
def sweep (q : Table n m) (lam : Rat) : Nat → Vector Bool n → Vector Rat n → Vector Rat n
  | 0, _, v => v
  | k + 1, T, v =>
    let c := indic T
    match (List.finRange n).find? (fun s => T[s] && O.esc q lam c s) with
    | none => v
    | some s => sweep q lam k (T.set s false) (v.set s lam)

/-- Lines 2–4. -/
def init (q : Table n m) : Vector Rat n :=
  Vector.ofFn fun s => if O.rq[s] = 0 then 0 else O.rq[s] + vmax fun (a : Fin m) => q[s][a]

/-- Insert into a strictly decreasing list. -/
def insertDesc (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: l => if y < x then x :: y :: l else if x = y then y :: l else y :: insertDesc x l

/-- `Q_x` in strictly decreasing order (line 5). -/
def thresholds (q : Table n m) : List Rat :=
  (List.finRange n).foldr (fun (s : Fin n) acc =>
    if O.rq[s] = 0 then (List.finRange m).foldr (fun (a : Fin m) acc => insertDesc q[s][a] acc) acc
    else acc) []

/-- Lines 6–8 for one threshold. -/
def round (q : Table n m) (v : Vector Rat n) (lam : Rat) : Vector Rat n :=
  O.sweep q lam n (Vector.ofFn fun s => decide (O.rq[s] = 0 ∧ v[s] < lam)) v

/-- **Algorithm 1**: the sound operator `𝒜`. -/
def sound (x : Vector Rat n) : Vector Rat n :=
  let q := O.table x
  (O.thresholds q).foldl (O.round q) (O.init q)

/-- `ε'` in round `j`. -/
def epsI (ε : Rat) (j : Nat) : Rat := ε / 2 ^ j

/-- Inner while loop of ERVI, with fuel. -/
def inner (δ : Rat) : Nat → Vector Rat n → Option (Vector Rat n)
  | 0, _ => none
  | k + 1, L =>
    let B := O.bellman L
    if ∀ s : Fin n, B[s] - L[s] ≤ δ then some L else inner δ k B

/-- For loop of ERVI: the first candidate with `A(U) ≤ U`, where `A` computes `𝒜`. Stops early
(with the same result, `none`) once `U` stops changing. -/
def forLoop (A : Vector Rat n → Vector Rat n) : Nat → Vector Rat n → Option (Vector Rat n)
  | 0, _ => none
  | k + 1, U =>
    let AU := A U
    if ∀ s : Fin n, AU[s] ≤ U[s] then some U
    else
      let U' := Vector.ofFn fun s => min U[s] AU[s]
      -- if `U` no longer changes, the remaining iterations repeat this one and fail too
      if U' = U then none else forLoop A k U'

/-- Outer loop of ERVI. -/
def rounds (A : Vector Rat n → Vector Rat n) (ε : Rat) (fuel : Nat) :
    Nat → Nat → Vector Rat n → Option (Vector Rat n × Vector Rat n)
  | 0, _, _ => none
  | k + 1, j, L =>
    match O.inner (epsI ε j) fuel L with
    | none => none
    | some L' =>
      match forLoop A (-(-(1 / epsI ε j)).floor).toNat (Vector.ofFn fun s => L'[s] + ε) with
      | some U => some (L', U)
      | none => rounds A ε fuel k (j + 1) L'

/-- ERVI with `𝒜` computed by `A`. -/
def erviWith (A : Vector Rat n → Vector Rat n) (ε : Rat) (fuel : Nat) :
    Option (Vector Rat n × Vector Rat n) :=
  O.rounds A ε fuel fuel 0 (Vector.replicate n 0)

/-- **Algorithm 2 (ERVI)**: bounds `L ≤ V ≤ U` with `U - L ≤ ε`, or `none` if out of fuel. -/
def ervi (ε : Rat) (fuel : Nat) : Option (Vector Rat n × Vector Rat n) :=
  O.erviWith O.sound ε fuel

/-! ### A faster `𝒜` (the optimizations of App. F of the paper)

`aff[t]` lists the state-action pairs whose oracle answer may depend on the value at `t` (for
sparse data: the pairs with `t` in their support). Instead of rescanning all states after each
promotion, a worklist holds the pairs that may newly escape; when `s` is promoted, only
`aff[s]` is re-queued. `T` is kept as a 0/1 vector `c` (`c[s] = 0` iff `s ∈ T`) and is only
shrunk; thresholds `≤ 0` are skipped. -/

/-- The worklist loop for one threshold, with fuel. Returns the new `c` and `v`. -/
def sweepFast (aff : Array (List (Fin n × Fin m))) (q : Table n m) (lam : Rat) :
    Nat → List (Fin n × Fin m) → Vector Rat n → Vector Rat n →
      Option (Vector Rat n × Vector Rat n)
  | 0, _, _, _ => none
  | _ + 1, [], c, v => some (c, v)
  | k + 1, (s, a) :: rest, c, v =>
    if c[s] = 0 ∧ lam ≤ q[s][a] ∧ 0 < O.calq c s a then
      let c' := c.set s.val 1 s.isLt
      sweepFast aff q lam k
        (((aff[s.val]?).getD []).filter (fun p => decide (c'[p.1] = 0 ∧ lam ≤ q[p.1][p.2])) ++ rest)
        c' (v.set s.val lam s.isLt)
    else sweepFast aff q lam k rest c v

/-- Group a list sorted by decreasing key into `(key, items)` blocks. -/
def groupDesc {α : Type} : List (Rat × α) → List (Rat × List α)
  | [] => []
  | (k, p) :: rest =>
    match groupDesc rest with
    | (k', ps) :: gs => if k = k' then (k, p :: ps) :: gs else (k, [p]) :: (k', ps) :: gs
    | [] => [(k, [p])]

/-- The pairs `(s, a)` with `r(s) = 0` and `q(s, a) > 0`, keyed by `q(s, a)`. -/
def zpairs (q : Table n m) : List (Rat × (Fin n × Fin m)) :=
  (List.finRange n).flatMap fun (s : Fin n) =>
    if O.rq[s] = 0 then
      (List.finRange m).filterMap fun (a : Fin m) =>
        if 0 < q[s][a] then some (q[s][a], (s, a)) else none
    else []

/-- The positive thresholds in decreasing order, each with its pairs. -/
def groups (q : Table n m) : List (Rat × List (Fin n × Fin m)) :=
  groupDesc ((O.zpairs q).mergeSort fun p p' => decide (p'.1 ≤ p.1))

/-- Run the worklist sweep for each threshold group. -/
def sweepAll (aff : Array (List (Fin n × Fin m))) (q : Table n m) (fuel : Nat) :
    List (Rat × List (Fin n × Fin m)) → Vector Rat n → Vector Rat n → Option (Vector Rat n)
  | [], _, v => some v
  | (lam, ps) :: gs, c, v =>
    match O.sweepFast aff q lam fuel ps c v with
    | none => none
    | some (c', v') => sweepAll aff q fuel gs c' v'

/-- **Algorithm 1 with worklists.** Falls back to `sound` if the fuel runs out (it does not:
the fuel bounds the number of queue operations). -/
def soundFast (aff : Array (List (Fin n × Fin m))) (x : Vector Rat n) : Vector Rat n :=
  let q := O.table x
  let fuel := n * m + aff.foldl (fun acc l => acc + l.length) 0 + 1
  let c0 := Vector.ofFn fun s => if O.rq[s] = 0 then (0 : Rat) else 1
  match O.sweepAll aff q fuel (O.groups q) c0 (O.init q) with
  | some v => v
  | none => O.sound x

end Oracle

/-! ### Oracles -/

section Box

variable {n : Nat}

/-- Mass when filling every state with `y ≤ t` to `u` and leaving the rest at `l`. -/
def massLE (l u y : Vector Rat n) (t : Rat) : Rat := vsum n fun s => if y[s] ≤ t then u[s] else l[s]

/-- The least value `t` of `y` with `massLE t ≥ m` (0 if none). -/
def theta (l u : Vector Rat n) (m : Rat) (y : Vector Rat n) : Rat :=
  (((List.finRange n).map fun s => y[s]).filter fun t => decide (m ≤ massLE l u y t)).min?.getD 0

/-- Greedy box filling: distribute mass `m` within `l ≤ e ≤ u`, preferring small `y`. -/
def boxFill (l u : Vector Rat n) (m : Rat) (y : Vector Rat n) : Vector Rat n :=
  let θ := theta l u m y
  let R := m - vsum n fun s => if y[s] < θ then u[s] else l[s]
  let W := vsum n fun s => if y[s] = θ then u[s] - l[s] else 0
  Vector.ofFn fun s =>
    if y[s] < θ then u[s]
    else if θ < y[s] then l[s]
    else if W = 0 then l[s] else l[s] + (u[s] - l[s]) * R / W

/-- Minimum entry (0 if `n = 0`). -/
def vmin (x : Vector Rat n) : Rat := ((List.finRange n).map fun s => x[s]).min?.getD 0

/-- Worst case over an `L₁` ball of radius `ρ` around `μ`. -/
def l1Value (μ : Vector Rat n) (ρ : Rat) (x : Vector Rat n) : Rat :=
  let t := min (ρ / 2) 1
  let b := boxFill (Vector.replicate n 0) μ t (Vector.ofFn fun s => -x[s])
  (vsum n fun s => μ[s] * x[s]) + t * vmin x - vsum n fun s => b[s] * x[s]

end Box

/-- Interval uncertainty: `𝒫(s, α) = {δ ∈ Δ(S) | lo ≤ δ ≤ hi}`. -/
structure IntervalData (n m : Nat) where
  /-- Rewards. -/
  r : Fin n → Rat
  /-- Lower bounds. -/
  lo : Fin n → Fin m → Fin n → Rat
  /-- Upper bounds. -/
  hi : Fin n → Fin m → Fin n → Rat

/-- The interval oracle. -/
def IntervalData.oracle {n m : Nat} (D : IntervalData n m) : Oracle n m where
  rq := Vector.ofFn D.r
  calq x s a :=
    let b := boxFill (Vector.ofFn (D.lo s a)) (Vector.ofFn (D.hi s a)) 1 x
    vsum n fun t => b[t] * x[t]

/-- Decidable check of the validity conditions (nonnegative rewards, `0 ≤ lo ≤ hi`, and
`∑ lo ≤ 1 ≤ ∑ hi`). -/
def IntervalData.valid {n m : Nat} (D : IntervalData n m) : Bool :=
  decide ((∀ s, 0 ≤ D.r s) ∧ ∀ s a, (∀ t, 0 ≤ D.lo s a t ∧ D.lo s a t ≤ D.hi s a t) ∧
    vsum n (D.lo s a) ≤ 1 ∧ 1 ≤ vsum n (D.hi s a))

/-- Sparse interval uncertainty: for each state and action, a list of successors `(t, lo, hi)`.
States not listed get probability 0. Repeated successors are added up. -/
structure SparseData (n m : Nat) where
  /-- Rewards. -/
  r : Fin n → Rat
  /-- Successors with bounds. -/
  supp : Fin n → Fin m → Array (Fin n × Rat × Rat)

/-- `min_{δ} ∑_t δ(t) x(t)` over the interval set given by the successor list `tr`. -/
def sparseValue {n : Nat} (tr : Array (Fin n × Rat × Rat)) (x : Vector Rat n) : Rat :=
  let l := Vector.ofFn fun i : Fin tr.size => tr[i].2.1
  let u := Vector.ofFn fun i : Fin tr.size => tr[i].2.2
  let y := Vector.ofFn fun i : Fin tr.size => x[tr[i].1]
  let b := boxFill l u 1 y
  vsum tr.size fun i => b[i] * y[i]

/-- The sparse interval oracle. -/
def SparseData.oracle {n m : Nat} (D : SparseData n m) : Oracle n m where
  rq := Vector.ofFn D.r
  calq x s a := sparseValue (D.supp s a) x

/-- `aff[t]`: the pairs with `t` in their support (one pass over all supports). -/
def SparseData.aff {n m : Nat} (D : SparseData n m) : Array (List (Fin n × Fin m)) :=
  (List.finRange n).foldl (fun acc s => (List.finRange m).foldl (fun acc a =>
    (D.supp s a).foldl (fun acc e => acc.modify e.1.val ((s, a) :: ·)) acc) acc)
    (Array.replicate n [])

/-- ERVI for sparse data, with the worklist implementation of `𝒜`. -/
def SparseData.ervi {n m : Nat} [NeZero m] (D : SparseData n m) (ε : Rat) (fuel : Nat) :
    Option (Vector Rat n × Vector Rat n) :=
  let aff := D.aff
  D.oracle.erviWith (D.oracle.soundFast aff) ε fuel

/-- Decidable validity check for sparse data. -/
def SparseData.valid {n m : Nat} (D : SparseData n m) : Bool :=
  decide ((∀ s, 0 ≤ D.r s) ∧ ∀ s a,
    (∀ i : Fin (D.supp s a).size, 0 ≤ (D.supp s a)[i].2.1 ∧ (D.supp s a)[i].2.1 ≤ (D.supp s a)[i].2.2) ∧
    vsum (D.supp s a).size (fun i => (D.supp s a)[i].2.1) ≤ 1 ∧
      1 ≤ vsum (D.supp s a).size (fun i => (D.supp s a)[i].2.2))

/-- `L∞` uncertainty: `𝒫(s, α) = {δ ∈ Δ(S) | ‖δ - μ‖∞ ≤ ρ}`. -/
structure LinfData (n m : Nat) where
  /-- Rewards. -/
  r : Fin n → Rat
  /-- Nominal distributions. -/
  mu : Fin n → Fin m → Fin n → Rat
  /-- Radii. -/
  rho : Fin n → Fin m → Rat

/-- The `L∞` ball as an interval set. -/
def LinfData.toInterval {n m : Nat} (D : LinfData n m) : IntervalData n m where
  r := D.r
  lo s a t := max 0 (D.mu s a t - D.rho s a)
  hi s a t := min 1 (D.mu s a t + D.rho s a)

/-- The `L∞` oracle. -/
def LinfData.oracle {n m : Nat} (D : LinfData n m) : Oracle n m := D.toInterval.oracle

/-- `L₁` uncertainty: `𝒫(s, α) = {δ ∈ Δ(S) | ‖δ - μ‖₁ ≤ ρ}`. -/
structure L1Data (n m : Nat) where
  /-- Rewards. -/
  r : Fin n → Rat
  /-- Nominal distributions. -/
  mu : Fin n → Fin m → Fin n → Rat
  /-- Radii. -/
  rho : Fin n → Fin m → Rat

/-- The `L₁` oracle. -/
def L1Data.oracle {n m : Nat} (D : L1Data n m) : Oracle n m where
  rq := Vector.ofFn D.r
  calq x s a := l1Value (Vector.ofFn (D.mu s a)) (D.rho s a) x

end RobustVI.Impl
