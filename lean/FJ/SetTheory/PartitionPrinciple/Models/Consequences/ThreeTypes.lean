import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPartition
import FJ.SetTheory.PartitionPrinciple.Cardinals.LocalTypes

/-! The three-way test of §13 specializes to the equality partition.
For the large alternative we additionally retain a wellorder on
the parents of every omitted child. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}



open Material.Cardinals
variable {c : Bin R.I} {x y : R.Point} {h : Good R e}

def Fits (h : Good R e) (D : R.V e) : Prop :=
  ∃ p, (Event.down e.d).seen p ∧
    ∀ i, has e i → h.labAt i ∈ D → R.ground.has p i

namespace Pair
variable (s : Pair (input x y) p c)

theorem omitted [Material.Sets (R.V e)] [Base (R.V e)]
    (f : Family R e) (l : s.Outside e) (a : Bounded.Ready (R:=R) s.q e)
    (u : (Event.down e.d).seen s.q) :
    WO (image (remainderSet (h.sort false) (h.read.see s.outsideName)) (ev h.parent)) := by
  refine ⟨_,Bounded.wellordered h a u ?_⟩
  intro _ z
  obtain ⟨w,b,rfl⟩ := (mem_image (fnEv h.parent)).mp z
  obtain ⟨v,k⟩ := inRemainder.mp b
  have m := Material.Cardinals.app (h.projection f) v
  obtain ⟨i,j,t,n,⟨q,_,g,d⟩,rfl,e⟩ := (h.arc f _ _).mp m
  refine ⟨j,n,?_,e⟩
  apply Classical.byContradiction
  intro notHeld
  obtain ⟨r,b,t'⟩ := h.above u g
  have y := outside s.first s.second s.aq s.size r.over (R.roster.later t' d) notHeld
  exact k (((l.labels h).names _).mpr ⟨r,i,b,t,y,rfl⟩)

theorem shape [Material.Sets (R.V e)] [Base (R.V e)]
    (fam : Family R e) (d : Input h x y) (diag : EqualityOn (h.read.see x) (h.read.see y))
    (ac : Material.ChoiceWO (R.V e)) (f : Material.FibreTest (h.sort true) h.parent)
    (hh : h.sort true ⊗ h.sort true ≼ h.sort true)
    (l : s.Inspected e) (a : Bounded.Ready (R:=R) s.q e)
    (u : (R.run.filter e).seen s.endMark) {L : Speech (R:=R) s.q} {B : Ledger L R.P}
    (v : s.inventory.Passed e.F L B) (b : Meaning (input x y) L e) :
    WO (h.read.see x) ∧ Fits h (h.read.see x) ∨ h.read.see x ≈ₛ h.sort true ∨ h.read.see x ≈ₛ h.sort false := by
  have D := d.elements b
  have Q := d.quotient b l.words
  have P := h.parents fam b.present
  rcases v.record.main with o|⟨r,j⟩|⟨_,j⟩
  · left
    obtain ⟨r,k,r'⟩ := b.present
    have g : (Event.down e.d).seen s.a.dia := ⟨r,k,Order.trans s.le₁ r'⟩
    have codes : ∀ z, z ∈ h.read.see x →
        ∃ i, has e i ∧ R.ground.has s.a.dia i ∧ z = h.labAt i := by
      intro z m
      obtain ⟨r,i,_,k,w,t⟩ := (D.names _).mp m
      exact ⟨i,k,o _ _ w,t⟩
    refine ⟨⟨_,Bounded.wellordered h l.small g codes⟩,s.a.dia,g,?_⟩
    intro i l m
    obtain ⟨j,t,v,k⟩ := codes _ m
    exact (h.distinct l t k).symm ▸ v
  · exact .inr (.inl ⟨singletonRows diag (injects Q P l.lowOut s.lowOut r),
      (injects P D l.lowIn s.lowIn j).cleaned⟩)
  have O := l.outside.labels h
  obtain ⟨_,k⟩ := l.outside.room h fam l.index u.2 l.other v.record.other
  exact .inr (.inr (largePart ac (h.projection fam) f hh d.sub
    (s.omitted fam l.outside a b.present) (l.tags.distinct h) k
      (injects (l.tags.copies h O) D l.highIn s.highIn j)))

end Pair

def checksType (x y : R.Point) (e : State R.D R.I) :=
  ∀ h : Good R e, ∀ [Material.Sets (R.V e)] [Base (R.V e)], Family R e → Input h x y →
    EqualityOn (h.read.see x) (h.read.see y) →
    Material.ChoiceWO (R.V e) → Material.FibreTest (h.sort true) h.parent →
    h.sort true ⊗ h.sort true ≼ h.sort true →
    WO (h.read.see x) ∧ Fits h (h.read.see x) ∨ h.read.see x ≈ₛ h.sort true ∨ h.read.see x ≈ₛ h.sort false

theorem handleType [Regime R] {x y : R.Point} (u : R.names.old x) (v : R.names.old y) :
    Possible (checksType x y) := by
  let s (m : R.P) := Classical.choice (Pair.existsAt (Columns.length (μ:=μ))
    (inputPinned u v) (inputChild x y) m.dia m.bits)
  have l (m : R.P) : m ≤ (s m).endMark :=
    ⟨Order.trans (s m).oldD (Order.trans (s m).le₁ (s m).over),fun t => (s m).oldK _ _ _ t⟩
  apply (hitImage (fun m => (s m).endMark) l).under
  intro m
  rcases Regime.cases (R:=R) with ⟨b,d⟩|b
  · apply (((s m).inspect.and (s m).dialogue).and (Bounded.prepare (R:=R) (s m).q)).map
    rintro e ⟨⟨l,k⟩,a⟩ u h _ _ fam d z w f hh
    obtain ⟨L,B,v,b⟩ := k u
    exact (s m).shape fam d z w f hh l a u v b
  apply ((s m).wideDetailed.and (Bounded.prepare (R:=R) (s m).q)).map
  rintro e ⟨l,a⟩ u h _ _ fam d z w f hh
  have v := (s m).presentAt u
  rcases l u h fam d with ⟨p,t⟩|⟨_,_,i,j⟩|⟨o,_,_,_,_,_,_,k,_,b,g⟩
  · obtain ⟨r,b,j⟩ := v
    exact .inl ⟨p,(s m).a.dia,⟨r,b,Order.trans (s m).le₁ j⟩,t⟩
  · exact .inr (.inl ⟨singletonRows z i,j.cleaned⟩)
  exact .inr (.inr (largePart w (h.projection fam) f hh d.sub
    ((s m).omitted fam o a v) k b g))

theorem typesWithBounds (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      ∀ D, Material.sub D (h.sort false) →
        WO D ∧ Fits h D ∨ D ≈ₛ h.sort true ∨ D ≈ₛ h.sort false) := by
  have z : Possible (fun e => ∀ x, Used R.names e x →
      ∀ y, Used R.names e y → checksType x y e) :=
    liftName fun _ u => liftName fun _ v => handleType u v
  apply (z.and (R.seed.and (R.square.and R.fibres))).map
  rintro e ⟨t,s,w,a⟩ h f _ _ D g
  obtain ⟨E,q,k⟩ := equalityOn D
  obtain ⟨x,u,rfl⟩ := h.read.total D
  obtain ⟨y,v,rfl⟩ := h.read.total E
  exact t x u y v h f ⟨f.located,u,v,g,q⟩ k (s h f).choiceWO (a h f) (w h f)

theorem threeTypes (R : Frame S) [Regime R] : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      ∀ D, Material.sub D (h.sort false) →
        WO D ∨ D ≈ₛ h.sort true ∨ D ≈ₛ h.sort false) := by
  apply R.typesWithBounds.map
  exact fun _ g h f _ _ D s => (g h f D s).imp_left And.left

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
