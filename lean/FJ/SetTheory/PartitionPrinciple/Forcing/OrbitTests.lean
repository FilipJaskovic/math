import FJ.SetTheory.PartitionPrinciple.Forcing.Names.CohenNames

/-! One family of dense ground sets for a single Cohen generic.
All arrays used to check covariance can be taken to be its translates. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section

variable {I κ H : Type 1} [Group H] [Action H I] {F : I → κ → Bool}

/-- Use a copy of the ground group to index the translated arrays. -/
structure Shift (H : Type 1) where
  g : H

namespace Shift

instance : Action H (Shift H) where
  smul g v := ⟨g*v.g⟩
  ident u := congrArg Shift.mk (Group.left u.g)
  compose a b v := congrArg Shift.mk (Group.assoc a b v.g)

def root : Shift H := ⟨1⟩

def row (F : I → κ → Bool) (u : Shift H) (i : I) := F (Inv.inv u.g • i)

theorem rootRow : row F (root : Shift H) = F := by
  funext i
  have h := undoAct (1 : H) i
  rw [Action.ident] at h
  exact congrArg F h

theorem move (g : H) (u : Shift H) (i : I) :
    row F (g • u) (g • i) = row F u i := by
  apply congrArg F
  apply actInjective (g*u.g)
  change (g*u.g) • (Inv.inv (g*u.g) • (g • i)) = _
  rw [undoAct,Action.compose,undoAct]

theorem read (u : Shift H) (c : Bits I κ) :
    (u.g • c).Read (row F u) ↔ c.Read F := by
  constructor
  · intro h i x b k
    have a := h _ _ _ ((Bits.shifted u.g c ..).mpr k)
    unfold row at a
    rwa [cancelAct] at a
  exact fun h i x b k => h _ x b k

end Shift

namespace Bits
variable (P : Bits I κ → Prop)

def decidedAt (g : H) (c : Bits I κ) :=
  P (g • c) ∨ ∀ d, (g • c).Extends d → ¬P d

theorem decidedDense (g : H) (a : Bits I κ) : a.Dense (decidedAt P g) := by
  intro c _
  by_cases h : ∃ e, (g • c).Extends e ∧ P e
  · obtain ⟨e,k,v⟩ := h
    have j := shiftExtends (Inv.inv g) k
    rw [cancelAct] at j
    exact ⟨_,j,.inl (by rwa [undoAct])⟩
  exact ⟨c,fun _ _ _ x => x,.inr fun d k v => h ⟨d,k,v⟩⟩

theorem decides (u : Shift H) (c : Bits I κ)
    (hit : ∃ e, e.Read F ∧ decidedAt P u.g e) :
    c.Meets (Shift.row F u) P := by
  intro x d
  obtain ⟨e,h,k⟩ := hit
  have w := (u.read e).mpr h
  rcases k with k|k
  · exact ⟨_,w,k⟩
  have a : c.Agree (u.g • e) :=
    fun {i j b b'} l r => (x i j b l).symm.trans (w i j b' r)
  obtain ⟨t,v,f⟩ := combine a
  obtain ⟨m,y,z⟩ := d t v
  exact (k m (fun i j b l => y _ _ _ (f i j b l)) z).elim

end Bits


variable {D G : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
open Ground (Above)
variable {J : Ground D I G} {q : D} {M V A : Type 1} {full : D → Prop}
  [Action H (Above q)] [OrderedAction H (Above q)] {p : D}

namespace Ground

namespace Choices
variable {side : Vertex (Above q) → Prop} {ok : D → I → Prop}
  (Z : Choices J p M M side ok)

def test (v : Vertex (Above q)) (e : side v) (m : Marked J κ) (i : I)
    (x : ok m.dia i) (n : M) :=
  let b := Z.get v e m.dia i x
  Copies.starts (t:=Batch.atFace (m:=m) b) (b.copies.subgroup n)

end Choices

variable (Z : Data J p q H κ M V A full) (R : Rows J κ q)

/-- The tests are specified by ground parameters. In the quotient
case only the tables admitted by the stock are included. -/
inductive Trial : (Bits I κ → Prop) → Prop where
  | apart (i j : I) : Trial (Bits.splits i j)
  | member (m : Marked J κ) {X : Table J κ} :
      R.stock.allows X → Trial (R.Project full m X)
  | near : Trial (Witnessed R.domain Z.near)
  | far : Trial (Witnessed R.domain Z.far)
  | low (v e m i x n) : Trial (Z.lower.test v e m i x n)
  | high (v e m i x n) : Trial (Z.upper.test v e m i x n)

def ArrayTest (P : Bits I κ → Prop) :=
  ∃ Q, Trial Z R Q ∧ ∃ g : H, P = Bits.decidedAt Q g

theorem arrayDense {P : Bits I κ → Prop} (h : ArrayTest Z R P) (c : Bits I κ) :
    c.Dense P := by
  obtain ⟨Q,_,g,rfl⟩ := h
  exact Bits.decidedDense _ _ _

def readsAll (F : I → κ → Bool) :=
  ∀ P, ArrayTest Z R P → ∃ c : Bits I κ, c.Read F ∧ P c

theorem seesAll (a : readsAll Z R F) (u : Shift H) (c : Bits I κ)
    {P : Bits I κ → Prop} (h : Trial Z R P) : c.Meets (Shift.row F u) P :=
  Bits.decides P u c (a _ ⟨_,h,u.g,rfl⟩)


def orbitArrays {a : Marked J κ}
    (base : a.dia = p) (l : a.Live F) (generic : readsAll Z R F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    Arrays Z R a (Shift H) where
  bit := Shift.row F
  covariant := fun g u i k => congrFun (Shift.move g u i) k
  length := length
  many := many
  live u := by
    have h : (u.g • a.bits).Read (Shift.row F u) := (u.read _).mpr l
    rw [(show u.g • a.bits = a.bits from (Z.basis base).fixed _)] at h
    exact h
  separates u i j _ := seesAll Z R generic u _ (.apart i j)
  resolves u _ h m := seesAll Z R generic u _ (.member m h)
  findNear u := seesAll Z R generic u _ .near
  findFar u := seesAll Z R generic u _ .far
  copyNear u v e m i x n := seesAll Z R generic u _ (.low v e m i x n)
  copyFar u v e m i x n := seesAll Z R generic u _ (.high v e m i x n)

end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.arrayDense
#print axioms DiagramForcing.Ground.orbitArrays
