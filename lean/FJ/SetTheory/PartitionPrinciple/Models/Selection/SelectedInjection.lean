import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.SelectedClauses

/-! The same inference applies to class tokens, individual labels,
and labelled copies. The tests for equality need only apply at
a retained common extension. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

variable {B W : Type 1} {T : Lines q B W} {bits : B → Bin R.I} {w : W → R.Point}


variable {r s : Above q}
theorem Good.common (h : Good R e) (a : here e r) (b : here e s) :
    ∃ t, here e t ∧ r ≤ t ∧ s ≤ t := by
  obtain ⟨p,u,x,y⟩ := (Event.down e.d).common _ _ a.2 b.2
  obtain ⟨t,f,k⟩ := u
  exact ⟨⟨t,Order.trans r.over (Order.trans x k)⟩,⟨h.kept _ f,Event.old f⟩,
    show r.val ≤ t from Order.trans x k,show s.val ≤ t from Order.trans y k⟩

theorem Good.above (h : Good R e) (v : (Event.down e.d).seen q)
    (a : (Event.down e.d).seen p) : ∃ t : Above q, here e t ∧ p ≤ t.val := by
  obtain ⟨u,⟨y,d,k⟩,l,c⟩ := (Event.down e.d).common _ _ v a
  exact ⟨⟨y,Order.trans l k⟩,⟨h.kept _ d,Event.old d⟩,Order.trans c k⟩

structure Decodes (h : Good R e) (X : Tokens (Above q) W)
    (w : W → R.Point) (A : R.V e → Prop) : Prop where
  names : ∀ z, A z ↔ ∃ r u, here e r ∧ has e u ∧ X.live r u ∧ z = h.read.see (w u)
  same : ∀ {r s t u v}, here e r → here e s → here e t → has e u → has e v →
    X.live r u → X.live s v → r ≤ t → s ≤ t →
    (X.same r u s v t ↔ h.read.see (w u) = h.read.see (w v))

variable {X : Tokens (Above q) W} {Y : Above q → R.I → Prop}
  {A Z : R.V e → Prop} {h : Good R e}

theorem Good.simple (h : Good R e) (X : Above q → R.I → Prop) (A : R.V e → Prop)
    (l : ∀ z, A z ↔ ∃ r i, here e r ∧ has e i ∧ X r i ∧ z = h.labAt i) :
    Decodes h (Tokens.simple X) point A where
  names := l
  same := fun _ _ _ u v _ _ _ _ => ⟨fun a => congrArg h.labAt a,h.distinct u v⟩

def sliced (bits : B → Bin R.I) (T : Lines q B W) (e : State R.Pos R.I) :=
  T.slice (fun a => (bits a).Read e.F)

/-- Only retained inputs require edges. This distinction matters when
there are more diagram positions than bits in a binary row. -/
structure CheckedAt (e : State R.Pos R.I) (X : Tokens (Above q) W)
    (Y : Above q → R.I → Prop) (E : Above q → W → R.I → Prop) : Prop where
  appears : ∀ r w, here e r → has e w → X.live r w → ∃ i, E r w i
  names : ∀ {r w i}, E r w i → X.live r w ∧ Y r i
  compare : ∀ {r s w i w' j t}, E r w i → E s w' j → r ≤ t → s ≤ t →
    (X.same r w s w' t ↔ i = j)

theorem align (x : Decodes h X w A)
    (c : CheckedAt e X Y (sliced bits T e))
    {u v : W} (a : here e r) (b : here e s) (l : has e u) (m : has e v)
    (f : sliced bits T e r u i) (g : sliced bits T e s v j) :
    h.read.see (w u) = h.read.see (w v) ↔ i = j := by
  obtain ⟨t,z,k,d⟩ := h.common a b
  rw [← x.same a b z l m (c.names f).1 (c.names g).1 k d]
  exact c.compare f g k d

theorem injectsAt (x : Decodes h X w A) (y : Decodes h (Tokens.simple Y) point Z)
    (a : Prepared bits w T e) (b : (picture bits w T).Supported q)
    (c : CheckedAt e X Y (sliced bits T e)) :
    Material.Injection A Z (h.read.see (picture bits w T).name) := by
  have f := a.edges h b
  constructor
  · constructor
    · intro z
      constructor
      · intro g
        obtain ⟨r,u,d,k,l,rfl⟩ := (x.names _).mp g
        obtain ⟨i,p,o,t⟩ := c.appears _ _ d k l
        obtain ⟨⟨v,j⟩,m,g',t'⟩ := a.picks r ((a.above _).mpr d.1) u k ⟨(p,i),o,t⟩
        obtain ⟨z₁,z₂⟩ := (a.c₃ _ _).mp m
        exact ⟨_,(f _ _).mpr ⟨r,u,v,j,d,k,z₁,z₂,g',t',rfl,rfl⟩⟩
      rintro ⟨v,t⟩
      obtain ⟨r,u,p,i,d,k,_,_,g,l,rfl,_⟩ := (f _ _).mp t
      exact (x.names _).mpr ⟨r,u,d,k,(c.names (w:=u) (r:=r) (i:=i) ⟨p,g,l⟩).1,rfl⟩
    · intro _ _ t
      obtain ⟨r,u,p,i,d,_,_,k,g,l,_,rfl⟩ := (f _ _).mp t
      exact (y.names _).mpr ⟨r,i,d,k,(c.names (w:=u) (r:=r) (i:=i) ⟨p,g,l⟩).2,rfl⟩
    intro _ _ _ v t
    obtain ⟨r,u,p,i,d,k,_,_,g,l,rfl,rfl⟩ := (f _ _).mp v
    obtain ⟨s,w,a,j,e,m,_,_,o,b,h',rfl⟩ := (f _ _).mp t
    exact congrArg h.labAt ((align x c d e k m (i:=i) (j:=j) ⟨p,g,l⟩ ⟨a,o,b⟩).mp h')
  intro _ _ _ v t
  obtain ⟨r,u,p,i,d,k,_,o,g,l,rfl,rfl⟩ := (f _ _).mp v
  obtain ⟨s,w,a,j,e,m,_,y,z,b,rfl,h'⟩ := (f _ _).mp t
  exact (align x c d e k m (i:=i) (j:=j) ⟨p,g,l⟩ ⟨a,z,b⟩).mpr (h.distinct o y h')

theorem injects (x : Decodes h X w A) (y : Decodes h (Tokens.simple Y) point Z)
    (a : Prepared bits w T e) (b : (picture bits w T).Supported q)
    (c : Checked X (Tokens.simple Y) (sliced bits T e)) :
    Material.Injection A Z (h.read.see (picture bits w T).name) :=
  injectsAt x y a b ⟨fun r w _ _ => c.appears r w,c.names,c.compare⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms injects
