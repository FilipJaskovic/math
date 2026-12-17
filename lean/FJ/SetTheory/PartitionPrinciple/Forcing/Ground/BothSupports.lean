import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FibreOutside

/-! Choose both supports in the ground, before testing any binary array.
One support handles the quotient, the second a single new parent fibre.
All the actions and clause tables refer to the same constructed order. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


namespace Setup
open Ground
variable {S : Setup M N} {a : Marked S.ground κ}
  {R : Rows S.ground κ a.dia}

structure Both (a : Marked S.ground κ) (R : Rows S.ground κ a.dia) where
  b : Marked S.ground κ
  later : a ≤ b
  same : b.dia = a.dia
  q : S.conditions
  r : S.conditions
  t : S.conditions
  qr : q ≤ r
  rt : r ≤ t
  full : t.Full
  j : labels N
  added : ¬q.contains j
  main : S.payload a.dia q κ
  next : S.payload r t κ
  split : main.choice b.bits R.domain
  flag : Tracks main
  marks : ∀ i, main.parents.parent i ↔ i.1 = true
  marks' : ∀ i, next.parents.parent i ↔ i.1 = true
  near : next.near = Final.Near r
  far : next.far = Final.Far r
  good : j.1 = true
  member : r.contains j

theorem chooseBoth (bound : Size M κ) (base : a.dia.Full) (R : Rows S.ground κ a.dia) :
    Nonempty (Both a R) := by
  obtain ⟨b,l,e,q,f,_,_,Z,y,_,_,u,v⟩ := S.exportData bound a base R.domain R.fixed
  obtain ⟨r,z,h,j,k,t,w⟩ := freshParent (S:=S) f
  obtain ⟨g,rg,gf⟩ := Tile.next S.fill r h S.unit S.D.spare
  let pick : Test.Pick (Vertex (Above g)) :=
    fun _ h => ⟨Classical.choose h,Classical.choose_spec h⟩
  let B := freeze (S:=S) h gf rg bound pick
  exact ⟨b,l,e,q,r,g,z.below,rg.below,gf,j,w,Z,B,y,v,u,fun _ => Iff.rfl,
    rfl,rfl,k,t⟩

namespace Both
variable (b : Both a R)

def firstRows : Rows S.ground κ b.q where
  stock := R.stock
  domain := R.domain
  row := R.row
  fixed := R.fixed.up b.main.over
  row_fixed _ k := R.row_fixed _ (k.under b.main.over)
  admitted := R.admitted

def singleFibre : Rows S.ground κ b.t where
  stock := R.stock
  domain := fibre S.ground κ b.j
  row := R.row
  fixed := (fibre_fixed (J:=S.ground) (κ:=κ) (p:=b.r) (j:=b.j) b.member).up b.rt
  row_fixed _ k := R.row_fixed _ (((k.under b.rt).under b.qr).under b.main.over)
  admitted := R.admitted

def inMiddle : Marked S.ground κ :=
  expand b.b b.r (b.same ▸ Order.trans b.main.over b.qr)

def last : Marked S.ground κ := expand b.inMiddle b.t b.rt

theorem strengthens : a ≤ b.last :=
  Order.trans b.later (Order.trans (expandLe _) (expandLe _))

theorem fixedData :
    Supports b.r b.singleFibre.domain ∧
      Avoids b.r b.singleFibre.domain b.next.far b.inMiddle.bits ∧
      b.inMiddle.bits.Dense (Witnessed b.singleFibre.domain b.next.near) :=
  S.atParent (b:=b.inMiddle) (p:=b.r) (j:=b.j) rfl b.member b.good b.next b.near b.far


theorem childTest (h : ∀ i m, (R.domain i).holds m → i.1 = false) :
    b.main.allChildren b.firstRows.domain := by
  intro i m u v
  have e := (b.marks i).mp v
  have n := h i m u
  rw [e] at n
  contradiction

theorem finalCases {Ω : Type 1} [Action (S.group b.q) Ω]
    (h : ∀ i m, (R.domain i).holds m → i.1 = false)
    (U : Arrays b.main b.firstRows b.b Ω)
    (T : b.firstRows.Presentation U.sig M S.slots S.D.A.P Tile.Full)
    (c : Coding (S.group b.q) Ω (Above b.q) M) (dbl : Arrays.Double M) :
    U.options T c dbl :=
  U.checkCases T c dbl (b.childTest h) R.fixed b.split

theorem finalFibre {Ω : Type 1} [Action (S.group b.t) Ω]
    (U : Arrays b.next b.singleFibre b.inMiddle Ω)
    (c : Coding (S.group b.t) Ω (Above b.t) M) :
    let p := b.next.book U.sig.toReadout b.fixedData.1
    Arrays.tests c (Arrays.parents b.next).names p.names ∧
      Arrays.tests c p.names (Arrays.parents b.next).names :=
  U.checkFibre c b.fixedData.1 b.fixedData.2.1 b.fixedData.2.2

end Both
end Setup

theorem Ordinals.package {a : Marked Ordinals.S.ground RowLength}
    (f : a.dia.Full) (R : Ground.Rows Ordinals.S.ground RowLength a.dia) :
    Nonempty (Setup.Both a R) := Setup.chooseBoth Ordinals.length f R

end
end DiagramStage.Construction
open DiagramStage.Construction
#print axioms Ordinals.package
#print axioms Setup.Both.strengthens
#print axioms Setup.Both.finalCases
#print axioms Setup.Both.finalFibre
