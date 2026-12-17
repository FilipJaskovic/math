import FJ.SetTheory.PartitionPrinciple.Models.Consequences.LocalLabels
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundWidth
import FJ.SetTheory.PartitionPrinciple.Models.Selection.ParentSupply

/-! The width of the parents and children is exactly the size of the
ground positions. One supported graph gives the lower bound. Applying
the row labelling theorem to a constant row gives the upper bound. -/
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

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}


theorem positions (R : Frame S) :
    Possible (fun e => ∀ h : Good R e, Family R e → ∀ [Sets (R.V e)],
      carrier h μ ≼ h.sort true) := by
  obtain ⟨p⟩ := R.initial
  obtain ⟨f,d,b⟩ := parentSupply p
  let y (i : μ) := point (f i)
  let r := Event.Stage.graph (fun _ : μ => True) (fun _ => none) digit y
  have old : R.names.old r := by
    constructor
    · refine ⟨[p],?_⟩
      intro g t
      have t' := t p (List.mem_singleton.mpr rfl)
      refine swapGraph (a:=id) (g:=g) (U:=fun _ : μ => True)
        (s:=fun _ => none) (x:=digit) (y:=y) ?_ (fun i s => ⟨i,s,rfl⟩)
      intro i a
      have m := moveBadge (D:=R.D) g (f i)
      rw [t' _ (b i).2] at m
      exact ⟨a,rfl,move_constant _ _,m⟩
    exact fun _ => HS_pair _ (HS_constant _ _) (pointOld _)
  apply ((listTest R.C μ).and ((Possible.each fun i => Possible.haveAt (f i)).and
    (Event.Stage.available (fun _ : μ => True) (fun _ => none) digit y))).map
  rintro e ⟨l,v,a⟩ h w _
  have m (x y) := h.read.edges a old x y
  refine Injection.cleaned (r:=h.read.see r) ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    refine (h.read.hasNumber l x).trans ?_
    constructor
    · rintro ⟨i,k,rfl⟩
      exact ⟨_,(m ..).mpr ⟨i,k,trivial,trivial,rfl,rfl⟩⟩
    rintro ⟨_,b⟩
    obtain ⟨i,k,_,_,u,_⟩ := (m ..).mp b
    exact ⟨i,k,u⟩
  · intro x z q
    obtain ⟨i,k,_,_,_,t⟩ := (m ..).mp q
    exact (h.onSide w _ _).mpr ⟨_,v i k,(b i).1,t⟩
  · intro x y z t u
    obtain ⟨i,k,_,_,rfl,rfl⟩ := (m ..).mp t
    obtain ⟨j,l',_,_,r,rfl⟩ := (m ..).mp u
    rw [h.read.num_inj l.toDigits k l' r]
  intro x y z t u
  obtain ⟨i,k,_,_,rfl,rfl⟩ := (m ..).mp t
  obtain ⟨j,l',_,_,rfl,r⟩ := (m ..).mp u
  rw [d (h.distinct (v i k) (v j l') r)]

theorem diagramWidth (R : Frame S) [Regime R] :
    Possible (fun e => ∀ h : Good R e, Family R e →
      ∀ [Sets (R.V e)] [Material.Pairing (R.V e)] [Base (R.V e)],
      Width (h.sort true) (carrier h μ) ∧
      Width (h.sort false) (carrier h μ)) := by
  apply ((positions R).and ((Row.localLabels R).and R.cardinalBasis)).map
  rintro e ⟨l,j,v⟩ h f _ _ _
  have k := v h f
  obtain ⟨o,t⟩ := j h f
  suffices w : Width (h.sort true) (carrier h μ) from ⟨w,k.widthB w⟩
  refine ⟨o,l h f,?_⟩
  intro X u m
  obtain ⟨D,z,r⟩ := asSubset (m.trans k.hb)
  obtain ⟨g,b⟩ := t _ (fnConst D) (fun _ _ => ⟨z,u.down r.bwd⟩)
  obtain ⟨i,a⟩ := k.hasB
  exact r.fwd.trans (embed (f:=fun x => ev g (pair i x)) (fun x => fnEv g ((Expr.const _).pair x))
    (fun e => (b i a _ e).1) (fun e c => (b i a _ e).2 _ c))

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
