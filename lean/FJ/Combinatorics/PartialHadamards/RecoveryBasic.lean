import FJ.Combinatorics.PartialHadamards.PathsPositive

/-!
# Local profiles and greedy choices

A profile compares endpoints. The witnesses at successive index budgets
need not be successive codes on a path. Greedy traces, in contrast, record
all intermediate codes, including the terminal one.
-/

namespace FJ.Combinatorics.PartialHadamards

/-- An exact finite count, witnessed by an enumeration without repetitions. -/
def HasCard {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ P x

namespace ModCode

variable {p h j k : Nat} {C E F : ModCode p h}

/-- The two periodic gain functions of Theorem B. -/
def gain20 (j : Nat) : Nat := (j/2)*18 + if j%2 = 0 then 0 else 6

def gain28 (j : Nat) : Nat := (j/3)*23 + if j%3 = 0 then 0 else if j%3 = 1 then 3 else 9

/-- Exact optimum for retained endpoints up to each local exponent. -/
structure LocalProfile (C : ModCode p h) (c : Nat) (G : Nat → Nat) : Prop where
  code : C.IsCode
  upper : ∀ F : ModCode p h, F.IsCode → rows C ⊆ rows F →
    ∀ j, j ≤ c → C.index F ≤ p^j → F.t ≤ C.t + G j
  attain : ∀ j, j ≤ c → ∃ F : ModCode p h, F.IsCode ∧ rows C ⊆ rows F ∧
    C.index F = p^j ∧ F.t = C.t + G j

/-- A largest positive gain, allowing ties. -/
structure GreedyMove (E F : ModCode p h) : Prop extends PositiveMove E F where
  best : ∀ G, PositiveMove E G → G.t ≤ F.t

/-- A positive move along which the deficit does not increase. -/
def Improving (E F : ModCode p h) : Prop := PositiveMove E F ∧ F.d ≤ E.d

/-- No positive move is possible. -/
def Terminal (E : ModCode p h) : Prop := ∀ F, ¬ PositiveMove E F

def GreedyTerminal (E F : ModCode p h) : Prop :=
  (∃ k, Path GreedyMove E F k) ∧ Terminal F

/-- All codes after the start, stopping exactly when no positive move exists. -/
inductive GreedyTrace : ModCode p h → List (ModCode p h) → Prop
  | stop {E : ModCode p h} : Terminal E → GreedyTrace E []
  | step {E F : ModCode p h} {l : List (ModCode p h)} :
      GreedyMove E F → GreedyTrace F l → GreedyTrace E (F :: l)

/-- Cost of completing after a specified first move, including that move.
The lower bound applies to every endpoint retaining the first batch. -/
structure FirstCost (E F : ModCode p h) (k : Nat) : Prop where
  first : GreedyMove E F
  deficit : F.d ≤ E.d
  lower : ∀ G : ModCode p h, G.IsCode → rows F ⊆ rows G → G.t = h → p^k ∣ E.index G
  attain : ∃ G : ModCode p h, G.t = h ∧ Path Improving F G (k-1)

/-- Two rounds with uniform branching and a strictly better second gain.
The last count concerns distinct endpoint codes. Positive paths identify
these with distinct final row sets. -/
structure TwoRounds (C : ModCode p h) (a b u v w : Nat) : Prop where
  code : C.IsCode
  larger : a < b
  first : HasCard (GreedyMove C) u
  first_gain : ∀ F, GreedyMove C F → F.t = C.t + a
  next : ∀ F, GreedyMove C F → HasCard (GreedyMove F) v
  last_gain : ∀ F G, GreedyMove C F → GreedyMove F G → G.t = F.t + b ∧ G.t = h
  final : HasCard (GreedyTerminal C) w

theorem Path.greedy_positive (hp : Path GreedyMove E F k) : Path PositiveMove E F k :=
  hp.mono fun h => h.toPositiveMove

theorem Path.improving_positive (hp : Path Improving E F k) : Path PositiveMove E F k :=
  hp.mono fun h => h.1

theorem Path.improving_deficit (hp : Path Improving E F k) : F.d ≤ E.d := by
  induction hp with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans ih h.2

end ModCode
end FJ.Combinatorics.PartialHadamards
