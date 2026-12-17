import FJ.SetTheory.PartitionPrinciple.Models.Consequences.ChildSquare
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.NaturalIndices
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ParentPowers

/-! Countable packets of parents and of all labels are absorbed in their respective sorts. -/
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
namespace Stream

omit [ArraySize] [DiagramStage.Index μ] [Columns μ] in
theorem short : Size Nat Index := ⟨ULift.down,fun _ _ t => congrArg ULift.up t⟩

def pack : PUnit.{2} → (Index → μ) → μ :=
  fun _ => Classical.choose ((Size.same μ).family short)

omit [DiagramStage.Index μ] in
theorem pack_inj {a b} {x y : Index → μ} (u : pack a x = pack b y) : a = b ∧ x = y :=
  ⟨Subsingleton.elim _ _,Classical.choose_spec ((Size.same μ).family short) u⟩

end Stream

open DiagramStage.Construction.Setup.Suborder.Frame.Stream (pack_inj domain)
variable {c : Bin R.I} {x y : R.Point}
namespace Pair
variable (s : Pair (input x y) p c)

theorem childStreams :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
        functions (domain h) (h.sort false) ≼ h.sort false) := by
  let A := s.outer.basis (a:=s.a) rfl
  have a := openInjection (s.firstRules.validBoth A Stream.pack pack_inj)
    Stream.name Stream.old Stream.shift
  apply ((a.and (Stream.ready R)).and (s.prepareOutside.and s.sameSpace)).map
  rintro e ⟨⟨l,n⟩,o,t⟩ ⟨v,r,b,z⟩ h f _ _
  have u : (Event.down e.d).seen s.q := ⟨r,b,Order.trans s.over z⟩
  have j := t u h f
  have d := s.labels (h:=h) f o u
  obtain ⟨_,m⟩ := l h ⟨e.F,1,v⟩ rfl _ _ (n.decodes h u d Ground.Arrays.combined_mono
      (fun {_ _} y {i} k => ((Ground.Arrays.together (Ω:=R.I) s.outer).agree (u:=i) y k).mpr)) d
  exact ((Same.refl _).functions j).fwd.trans (m.cleaned.trans j.bwd)

theorem parentStreams :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
        functions (domain h) (h.sort true) ≼ h.sort true) := by
  let A := s.outer.basis (a:=s.a) rfl
  have a := openInjection (s.firstRules.validParents A Stream.pack pack_inj)
    Stream.name Stream.old Stream.shift
  apply (a.and (Stream.ready R)).map
  rintro e ⟨l,n⟩ ⟨v,r,b,z⟩ h f _ _
  have u : (Event.down e.d).seen s.q := ⟨r,b,Order.trans s.over z⟩
  have d := h.parents f u
  obtain ⟨_,m⟩ := l h ⟨e.F,1,v⟩ rfl _ _ (n.decodes h u d
      (fun {_ _} y {_} k => ⟨R.ground.mono y k.1,k.2⟩)
      (fun {_ _} _ {_} k b => ⟨k,b.2⟩)) d
  exact m.cleaned

end Pair

theorem countablePowers (R : Frame S) : Possible (fun e => ∀ h : Good R e, Family R e →
    ∀ [Material.Sets (R.V e)] [Base (R.V e)],
      Omega (Stream.naturals h) ∧ ∀ v, functions (Stream.naturals h) (h.sort v) ≈ₛ h.sort v) := by
  obtain ⟨j,_⟩ := R.inhabits
  let x : R.Point := point j
  have u : R.names.old x := pointOld _
  let s (m : R.P) := Classical.choice (Pair.existsAt (Columns.length (μ:=μ))
    (inputPinned u u) (inputChild x x) m.dia m.bits)
  have l (m : R.P) : m ≤ (s m).endMark :=
    ⟨Order.trans (s m).oldD (Order.trans (s m).le₁ (s m).over),fun t => (s m).oldK _ _ _ t⟩
  have b := hitImage (fun m => (s m).endMark) l
  apply ((Stream.standard R).and ((b.under fun m => (s m).parentStreams).and
    (b.under fun m => (s m).childStreams))).map
  rintro e ⟨a,y,z⟩ h f _ _
  refine ⟨a.omegaModel h,fun v => ⟨((a.equalIndices h).functions (Same.refl _)).fwd.trans ?_,
    const_le (a.omegaModel h).inh _⟩⟩
  cases v
  · exact z h f
  exact y h f

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
