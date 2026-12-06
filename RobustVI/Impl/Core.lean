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

/-- For loop of ERVI: the first candidate with `𝒜(U) ≤ U`. -/
def forLoop : Nat → Vector Rat n → Option (Vector Rat n)
  | 0, _ => none
  | k + 1, U =>
    let A := O.sound U
    if ∀ s : Fin n, A[s] ≤ U[s] then some U
    else forLoop k (Vector.ofFn fun s => min U[s] A[s])

/-- Outer loop of ERVI. -/
def rounds (ε : Rat) (fuel : Nat) :
    Nat → Nat → Vector Rat n → Option (Vector Rat n × Vector Rat n)
  | 0, _, _ => none
  | k + 1, j, L =>
    match O.inner (epsI ε j) fuel L with
    | none => none
    | some L' =>
      match O.forLoop (-(-(1 / epsI ε j)).floor).toNat (Vector.ofFn fun s => L'[s] + ε) with
      | some U => some (L', U)
      | none => rounds ε fuel k (j + 1) L'

/-- **Algorithm 2 (ERVI)**: bounds `L ≤ V ≤ U` with `U - L ≤ ε`, or `none` if out of fuel. -/
def ervi (ε : Rat) (fuel : Nat) : Option (Vector Rat n × Vector Rat n) :=
  O.rounds ε fuel fuel 0 (Vector.replicate n 0)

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
