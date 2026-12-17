import FJ.SetTheory.PartitionPrinciple.Models.Consequences.ReadRanks
import FJ.SetTheory.PartitionPrinciple.Cardinals.RowLabels

/-! Apply the support identifiers to a family of wellorderable subsets
of the child set. The graph of the family is the only additional
parameter that the supporting diagram needs to fix. -/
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
namespace Row
variable {x : R.Point}

theorem supportedTable (a : R.names.old x) : Possible (fun e =>
    ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)],
    ∃ q g, (Event.down e.d).seen q ∧ fixes q x ∧ TableFor h q g) := by
  let m (d : R.P) := Classical.choose (fullSupport a d)
  have k (d : R.P) : d ≤ m d ∧ Full (m d).dia ∧ fixes (m d).dia x :=
    Classical.choose_spec (fullSupport a d)
  let s (d : R.P) := Classical.choice (Pair.existsAt (Columns.length (μ:=μ))
    (inputPinned a a) (inputChild x x) (m d).dia (m d).bits)
  have l (d : R.P) : d ≤ (s d).endMark :=
    Order.trans (k d).1 (show m d ≤ (s d).endMark from
      ⟨Order.trans (s d).oldD (Order.trans (s d).le₁ (s d).over),
        fun t => (s d).oldK _ _ _ t⟩)
  apply ((hitImage (fun d => (s d).endMark) l).and (Possible.each fun d => (s d).table)).map
  rintro e ⟨⟨d,u,t⟩,v⟩ h f _
  obtain ⟨g,r⟩ := v d u t h f
  exact ⟨(s d).q,g,downInitial (s d).over t.2,
    fun _ b => (k d).2.2 _ (b.under (Order.trans (s d).oldD (s d).le₁)),r⟩

def alphabet (h : Good R e) := h.read.see (numbers R.C μ)

theorem localLabels (R : Frame S) [Regime R] : Possible (fun e =>
    ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)] [Base (R.V e)],
    WO (alphabet h) ∧ LocalLabels (h.sort false) (alphabet h)) := by
  apply (((liftName (fun _ t => supportedTable (R:=R) t)).and (enclosure R)).and
    (R.smallRows.and (listTest R.C μ))).map
  rintro e ⟨⟨w,v⟩,b,n⟩ h f _ _
  refine ⟨⟨_,h.read.order n⟩,?_⟩
  intro F d m
  obtain ⟨X,_,z⟩ := Material.graph (h.sort false) (h.sort false)
    (p:=fun x y => x ∈ h.sort false ∧ y ∈ F x)
    (isDefined₂ (p:=fun x y => x ∈ h.sort false ∧ y ∈ F x)
      (fun x y => .and (x.mem (.const _)) (y.mem (d x))))
    (fun x y ⟨u,t⟩ => ⟨u,(m x u).1 y t⟩)
  obtain ⟨x,u,rfl⟩ := h.read.total X
  obtain ⟨q,g,_,t,l⟩ := w x u h f
  apply Material.Cardinals.Table.labels (g:=g) _ (h.read.order n) d
  intro a k
  obtain ⟨i,c,_,rfl⟩ := (h.onSide f false _).mp k
  obtain ⟨r,y,o⟩ := b h f _ (m _ k).1 (m _ k).2
  have p : Enclosed h (h.read.see x) i r := fun j a z' => o j a ((z ..).mp z').2
  have follows (j : R.I) (a : has e j) (b : h.labAt j ∈ F (h.labAt i)) :
      boundTo e q i j := fun s s' d' =>
    v _ u _ c _ s'.1 (fun _ c => t _ (c.under s.over)) d' s'.2 h ⟨r,y,p⟩ _ a
      ((z ..).mpr ⟨k,b⟩)
  intro b a
  obtain ⟨j,j',_,rfl⟩ := (h.onSide f _ _).mp ((m _ k).1 _ a)
  constructor
  · obtain ⟨m',m'',w⟩ := l.all i c j j'
    exact ⟨_,(h.read.hasNumber n _).mpr ⟨m',m'',rfl⟩,w⟩
  intro m' w d y a' z'
  obtain ⟨m',g',rfl⟩ := (h.read.hasNumber n _).mp w
  obtain ⟨k',u',_,rfl⟩ := (h.onSide f _ _).mp ((m _ k).1 _ a')
  exact congrArg h.labAt (l.unique _ c _ g' _ j' _ u' (follows j j' a)
    (follows k' u' a') d z')

end Row

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
