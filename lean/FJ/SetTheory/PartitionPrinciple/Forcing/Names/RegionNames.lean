import FJ.SetTheory.PartitionPrinciple.Forcing.Names.PacketNames

/-! Names for the parameters of the final comparison. The ordered
list of old labels has simultaneous support on the initial placement. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace ProductName
open Ground
variable {H W : Type 1} [Group H] [Action H I] [Action H (Above q)]
  {B : Basis H I κ} {u : Form}

open Tokens

def emptyBits (I κ : Type 1) : Bits I κ where
  bit _ _ _ := False
  clear := fun h => h.elim
  thin := ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun _ => none,fun _ _ _ h => h.elim⟩

def here (r : Above q) : Node D I κ := ⟨emptyBits I κ,r.val⟩

def region (U : Above q → I → Prop) : (S κ).Raw (Node D I κ) :=
  (L κ).build here U label

theorem region_eval (t : ∃ r, d.seen r) (U : Above q → I → Prop) :
    (S κ).eval (on F d) (region U) = Assemble.image (unionAt (d.above q) U) (reads F) := by
  funext x
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨r,i,h,a,e⟩
    exact ⟨i,⟨r,h.2,a⟩,(label_eval t i).symm.trans e⟩
  rintro ⟨i,⟨r,h,a⟩,rfl⟩
  exact ⟨r,i,⟨fun _ _ _ f => f.elim,h⟩,a,label_eval t i⟩

theorem region_HS (k : Fixing J q H) (fixers : Exhausts k) (covers : ∀ i, ∃ r, J.has r i)
    {U : Above q → I → Prop} (mov : ∀ a : H, ∀ r i, U r i → U (a • r) (a • i)) :
    (S κ).HS (G:=G) J.Fix (region U) := by
  refine Form.build_HS _ (r:=q) ?_ (fun _ i _ => label_HS (covers i))
  have go (g : G) (h : J.Fix q g) (r : Above q) (i : I) (a : U r i) :
      ∃ s j, here (κ:=κ) (I:=I) s = g • here r ∧ U s j ∧
        label j = (L κ).shift g (label (D:=D) i) := by
    obtain ⟨b,rfl⟩ := fixers g h
    refine ⟨b • r,b • i,?_,mov b r i a,by rw [label_shift,k.index]⟩
    unfold here
    rw [k.acts]
    rfl
  exact fun g h => Form.build_fixed g (go g h) (go _ (Sites.Fix.inv h))

variable {p : D}

def old (J : Ground D I G) (p : D) :
    (Many PUnit.{2} (Subtype (J.has p)) κ).Raw (Node D I κ) :=
  ⟨PUnit.unit,fun i => label i.val⟩

theorem old_HS (J : Ground D I G) (p : D) :
    (Many PUnit.{2} (Subtype (J.has p)) κ).HS (G:=G) J.Fix (old J p) := by
  refine ⟨⟨p,?_⟩,fun i => label_HS ⟨_,i.property⟩⟩
  intro g h
  exact Packet.ext rfl (fun i => label_fixed i.property g h)

theorem old_eval (J : Ground D I G) (p : D) (t : ∃ r, d.seen r) :
    (fun z => ∃ i, ((Many PUnit.{2} (Subtype (J.has p)) κ).eval (on F d) (old J p)).data i = z) =
    Assemble.image (J.has p) (reads F) := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,(label_eval t i.val).symm⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨⟨i,h⟩,label_eval t i⟩

variable [OrderedAction H (Above q)] {M V A : Type 1} {full : D → Prop}
  (Z : Data J p q H κ M V A full)
open Arrays

include Z in
theorem cover : ∀ i, ∃ r, J.has r i := by
  intro i
  obtain ⟨r,_,a⟩ := Z.wide.allAt p i
  exact ⟨r,a⟩

theorem regions_HS (fixers : Exhausts Z.pos.fix) :
    (S κ).HS (G:=G) J.Fix (region (inParents Z)) ∧
    (S κ).HS (G:=G) J.Fix (region (inOuter Z)) := by
  constructor
  · refine region_HS Z.pos.fix fixers (cover Z) ?_
    intro a r i h
    unfold inParents
    rw [Z.pos.fix.acts,Z.pos.fix.index,J.moved,← Z.pos.fix.index,Z.parents.moves]
    exact h
  refine region_HS Z.pos.fix fixers (cover Z) ?_
  intro a r i h
  unfold inOuter
  rw [Z.window.moved,Z.pos.fix.acts,Z.pos.fix.acts,Z.pos.fix.index,J.moved,J.moved]
  exact h


variable (R : Rows J κ q)

def edges : (Gph (L κ) κ).Raw (Node D I κ) :=
  (Two κ).build mark (fun m z => (R.row z.1 z.2).holds m)
    (fun z : I × I => (label z.1,label z.2))

theorem edges_HS (covers : ∀ i, ∃ r, J.has r i) :
    (Gph (L κ) κ).HS (G:=G) J.Fix (edges R) := by
  refine Form.build_HS _ (r:=q) ?_
    (fun _ z _ => ⟨label_HS (covers z.1),label_HS (covers z.2)⟩)
  have go (g : G) (h : J.Fix q g) (p : Marked J κ) (w : I × I) (a : (R.row w.1 w.2).holds p) :
      ∃ (s : Marked J κ) (z : I × I), mark s = g • mark p ∧ (R.row z.1 z.2).holds s ∧
        (label z.1,label z.2) = (Two κ).shift g (label (D:=D) w.1,label w.2) := by
    refine ⟨g • p,(g • w.1,g • w.2),rfl,?_,
      Prod.ext (label_shift g w.1).symm (label_shift g w.2).symm⟩
    have e := (sent g (R.row w.1) p w.2).mpr a
    rwa [R.row_fixed g h] at e
  exact fun g h => Form.build_fixed g (go g h) (go _ (Sites.Fix.inv h))

theorem edges_eval (t : ∃ r, d.seen r) :
    relation (u:=L κ) F d (edges R) =
      fun y z => ∃ i, reads F i = y ∧ ProductName.value F d (R.row i) z := by
  funext y z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨p,⟨i,j⟩,⟨c,v⟩,a,k⟩
    change ((L κ).eval (on F d) (label i),(L κ).eval (on F d) (label j)) = (y,z) at k
    rw [label_eval t,label_eval t] at k
    exact ⟨i,(Prod.mk.inj k).1,p,j,v,c,a,(Prod.mk.inj k).2⟩
  rintro ⟨i,rfl,p,j,v,c,a,rfl⟩
  exact ⟨p,(i,j),⟨c,v⟩,a,Prod.ext (label_eval t _) (label_eval t _)⟩

end ProductName
end
end DiagramForcing

open DiagramForcing.ProductName
#print axioms regions_HS
#print axioms edges_HS
#print axioms edges_eval
#print axioms old_HS
#print axioms old_eval
