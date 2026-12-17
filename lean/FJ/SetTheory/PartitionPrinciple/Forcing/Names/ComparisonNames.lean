import FJ.SetTheory.PartitionPrinciple.Forcing.Names.RegionNames

/-! One list of names for all five maps and their parameters.
Symmetry is verified without using any genericity assumption. The
value calculation uses one diagram filter on the original order. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace ProductName

structure Comparison (D I κ U : Type 1) where
  X : (S κ).Raw (Node D I κ)
  E : (Gph (L κ) κ).Raw (Node D I κ)
  oldList : (Many PUnit.{2} U κ).Raw (Node D I κ)
  parents : (S κ).Raw (Node D I κ)
  outer : (S κ).Raw (Node D I κ)
  lowOut : (Gph (S κ) κ).Raw (Node D I κ)
  lowIn : (Gph (L κ) κ).Raw (Node D I κ)
  highOut : (Gph (S κ) κ).Raw (Node D I κ)
  highIn : (Gph (Many DiagramForcing.Two PUnit.{2} κ) κ).Raw (Node D I κ)
  room : (Gph (L κ) κ).Raw (Node D I κ)

namespace Comparison
variable {U : Type 1} (T : Comparison D I κ U)

structure HS (J : Ground D I G) : Prop where
  X : (S κ).HS (G:=G) J.Fix T.X
  E : (Gph (L κ) κ).HS (G:=G) J.Fix T.E
  oldList : (Many PUnit.{2} U κ).HS (G:=G) J.Fix T.oldList
  parents : (S κ).HS (G:=G) J.Fix T.parents
  outer : (S κ).HS (G:=G) J.Fix T.outer
  lowOut : (Gph (S κ) κ).HS (G:=G) J.Fix T.lowOut
  lowIn : (Gph (L κ) κ).HS (G:=G) J.Fix T.lowIn
  highOut : (Gph (S κ) κ).HS (G:=G) J.Fix T.highOut
  highIn : (Gph (Many DiagramForcing.Two PUnit.{2} κ) κ).HS (G:=G) J.Fix T.highIn
  room : (Gph (L κ) κ).HS (G:=G) J.Fix T.room

variable (F : I → κ → Bool) (d : Cone D)

def graphs : Assemble.Five (κ → Prop) where
  lowOut := relation F d T.lowOut
  lowIn := relation F d T.lowIn
  highOut := relation F d T.highOut
  highIn := relation F d T.highIn
  room := relation F d T.room

def listed (z : κ → Prop) :=
  ∃ i, ((Many PUnit.{2} U κ).eval (on F d) T.oldList).data i = z

def correct :=
  (T.graphs F d).certificate ((S κ).eval (on F d) T.X) (relation F d T.E)
    (T.listed F d) ((S κ).eval (on F d) T.parents) ((S κ).eval (on F d) T.outer) ∧
  ∀ z, (S κ).eval (on F d) T.outer z → ¬ (S κ).eval (on F d) T.parents z

end Comparison
end ProductName
end
end DiagramForcing

namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

open ArrayOrbit OneFilter
variable {r t : D} {H' : Type 1} [Group H'] [Action H' I] [Action H' (Above t)]
  [OrderedAction H' (Above t)] {Z' : Data J r t H' κ M V A full}
  {R' : Rows J κ t} {a' : Marked J κ}
  {f : Above t → I → Prop}

open ProductName Assemble
namespace Alongside
variable (B : Alongside Z R a Z' R' a' f)
  (s : Grounds (Z.basis B.start).Below (Above q) (Table J κ) I)
  (w : Clauses (Z'.basis B.openAt).Below (Above t) I I)
  {d : Cone D}


def terms : Comparison D I κ (Subtype (J.has p)) where
  X := table R.domain
  E := edges R
  oldList := old J p
  parents := region (inParents Z)
  outer := region (inOuter Z)
  lowOut := graph table (B.mainGraphs s).lowOut
  lowIn := graph label (B.mainGraphs s).lowIn
  highOut := graph table (B.mainGraphs s).highOut
  highIn := graph many (B.mainGraphs s).highIn
  room := graph label (B.otherGraph w)

theorem terms_HS (main : Exhausts Z.pos.fix) (later : Exhausts Z'.pos.fix) :
    (B.terms s w).HS J where
  X := table_HS (cover Z) R.fixed
  E := edges_HS R (cover Z)
  oldList := old_HS J p
  parents := (regions_HS Z main).1
  outer := (regions_HS Z main).2
  lowOut := rows_HS _ (cover Z) main B.faithful B.stable s.lowOut
  lowIn := single_HS _ (cover Z) main s.lowIn
  highOut := rows_HS _ (cover Z) main B.faithful B.stable s.highOut
  highIn := doubled_HS _ (cover Z) main s.highIn
  room := single_HS _ (cover Z') later w

theorem terms_value (seen : d.seen t) :
    (B.terms s w).graphs F d =
    atSecond (B.mainGraphs s) (B.otherGraph w)
      (fun b => b.val.Read F) (fun b => b.val.Read F)
      (d.above q) (d.above t) (reads F) (ProductName.value F d) := by
  have h : ∃ r, d.seen r := ⟨_,seen⟩
  unfold Comparison.graphs terms atSecond
  simp only [rows_value _ h,single_value _ h,many_value _ h]
  rfl


theorem correct (seen : d.seen t) (fi : Function.Injective F)
    (prep : B.witnessed s w F)
    (generic : ∀ (v : R.Resolves full F) (z : R.checks F),
      OneFilter.generic (R.language Z.wide v z) J.has t d) :
    (B.terms s w).correct F d := by
  obtain ⟨v,z,k⟩ := prep
  have u : ∃ r, d.seen r := ⟨t,seen⟩
  have out := Ledger.conclusion (R.ledger Z.wide v z) Marked.dia d (reads F)
    k (R.literal Z.wide v z) seen (generic v z) (ProductName.injective fi)
  unfold Comparison.correct
  rw [B.terms_value s w seen]
  have oldEq : (B.terms s w).listed F d = Assemble.image (J.has p) (reads F) :=
    old_eval J p u
  rw [oldEq]
  dsimp only [terms]
  rw [table_eval u,edges_eval R u,region_eval u,region_eval u]
  exact out

end Alongside
end Ground
end
end DiagramForcing

open DiagramForcing.Ground.Alongside
#print axioms terms_HS
#print axioms terms_value
#print axioms correct
