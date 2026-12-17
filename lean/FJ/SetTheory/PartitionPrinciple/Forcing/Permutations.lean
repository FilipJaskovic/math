import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity
import FJ.SetTheory.PartitionPrinciple.Forcing.TileGround

/-!
The full group preserving the two sorts. Two exchanges through a
disjoint temporary copy extend a small partial matching, even when
the original domain and range overlap.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open DiagramStage.Construction (Size Capacity)
variable {kind : I → Bool} {M X Y N : Type 1}

structure Perm (kind : I → Bool) where
  go : I → I
  back : I → I
  left : ∀ i, back (go i) = i
  right : ∀ i, go (back i) = i
  sort : ∀ i, kind (go i) = kind i

namespace Perm
theorem ext {g h : Perm kind} (e : ∀ i, g.go i = h.go i) : g = h := by
  have b : g.back = h.back := by
    funext i
    exact (congrArg g.back (((h.right i).symm.trans (e _).symm))).trans (g.left _)
  cases g
  cases h
  obtain rfl := funext e
  cases b
  rfl

def compose (g h : Perm kind) : Perm kind where
  go := g.go ∘ h.go
  back := h.back ∘ g.back
  left i := by simp only [Function.comp_apply,g.left,h.left]
  right i := by simp only [Function.comp_apply,h.right,g.right]
  sort i := (g.sort _).trans (h.sort _)

def reverse (g : Perm kind) : Perm kind :=
  ⟨g.back,g.go,g.right,g.left,fun i => (g.sort _).symm.trans (congrArg kind (g.right i))⟩

instance : Group (Perm kind) where
  mul := compose
  inv := reverse
  ofNat := ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  assoc _ _ _ := ext (fun _ => rfl)
  left _ := ext (fun _ => rfl)
  right _ := ext (fun _ => rfl)
  left_inv g := ext g.left
  right_inv g := ext g.right

instance : Action (Perm kind) I where
  smul := Perm.go
  ident _ := rfl
  compose _ _ _ := rfl

theorem exchange {X : Type _} (u v : X → I) (a : Function.Injective u) (b : Function.Injective v)
    (e : ∀ x, kind (u x) = kind (v x)) (d : ∀ x y, u x ≠ v y) :
    ∃ g : Perm kind, ∀ x, g • u x = v x := by
  classical
  let f : I → I := fun i =>
    if h : ∃ x, u x = i then v (Classical.choose h)
    else if h : ∃ x, v x = i then u (Classical.choose h)
    else i
  have p : ∀ x, f (u x) = v x := by
    intro x
    have h : ∃ y, u y = u x := ⟨x,rfl⟩
    unfold f
    rw [dif_pos h,a (Classical.choose_spec h)]
  have q : ∀ x, f (v x) = u x := by
    intro x
    have h : ∃ y, v y = v x := ⟨x,rfl⟩
    have k : ¬ ∃ y, u y = v x := fun ⟨y,r⟩ => d _ _ r
    unfold f
    rw [dif_neg k,dif_pos h,b (Classical.choose_spec h)]
  have t : ∀ i, f (f i) = i ∧ kind (f i) = kind i := by
    intro i
    by_cases h : ∃ x, u x = i
    · obtain ⟨x,rfl⟩ := h
      rw [p, q]
      exact ⟨rfl,(e x).symm⟩
    by_cases k : ∃ x, v x = i
    · obtain ⟨x,rfl⟩ := k
      rw [q, p]
      exact ⟨rfl,e x⟩
    have r : f i = i := by unfold f; rw [dif_neg h,dif_neg k]
    rw [r,r]
    exact ⟨rfl,rfl⟩
  exact ⟨⟨f,f,fun i => (t i).1,fun i => (t i).1,fun i => (t i).2⟩,p⟩

instance : Colored (Perm kind) kind where
  stable g := g.sort
  orbit i j h := by
    by_cases u : i = j
    · exact ⟨1,u⟩
    obtain ⟨g,a⟩ := exchange (X:=Unit) (fun _ => i) (fun _ => j)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => h) (fun _ _ => u)
    exact ⟨g,a ()⟩
end Perm


/-- An injection of a fresh copy of any small list off any given small
range. At the successor cardinal the required product injection is
just wellordered cardinal arithmetic. -/
structure Larger (M N : Type 1) : Prop where
  big : ¬ Size M N
  product : Size N (N × M)

def reserve (M : Type 1) (kind : I → Bool) :=
  ∀ {X Y : Type 1}, Size M X → Size M Y → ∀ (c : X → Bool) (f : Y → I),
    ∃ z : X → I, Function.Injective z ∧ (∀ x, kind (z x) = c x) ∧
      ∀ x y, z x ≠ f y

theorem Larger.reserve (h : Larger M N) :
    reserve M (fun i : Bool × N => i.1) := by
  intro X Y a b c f
  obtain ⟨m,hm⟩ := a
  obtain ⟨pack,k⟩ := h.product
  have e : ∃ n : N, ∀ i y, pack (n,i) ≠ (f y).2 := by
    apply Classical.byContradiction
    intro p
    apply h.big
    have r : ∀ n : N, ∃ y, ∃ i, pack (n,i) = (f y).2 := by
      intro n
      apply Classical.byContradiction
      intro s
      exact p ⟨n,fun i y t => s ⟨y,i,t⟩⟩
    apply b.via (fun n => Classical.choose (r n))
    intro n d u
    obtain ⟨i,t⟩ := Classical.choose_spec (r n)
    obtain ⟨j,v⟩ := Classical.choose_spec (r d)
    exact (Prod.mk.inj (k (t.trans ((congrArg (fun y => (f y).2) u).trans v.symm)))).1
  obtain ⟨n,r⟩ := e
  exact ⟨fun x => (c x,pack (n,m x)),fun _ _ v => hm (Prod.mk.inj (k (Prod.mk.inj v).2)).2,
    fun _ => rfl,fun _ _ v => r _ _ (Prod.mk.inj v).2⟩

variable [Capacity M]

theorem reserve.extend (r : reserve M kind) (a : Size M X)
    (u v : X → I) (b : Function.Injective u) (e : Function.Injective v)
    (c : ∀ x, kind (u x) = kind (v x)) :
    ∃ g : Perm kind, ∀ x, g • u x = v x := by
  obtain ⟨z,k,t,d⟩ := r a (a.sum a) (kind ∘ u) (Sum.elim u v)
  obtain ⟨g,p⟩ := Perm.exchange u z b k (fun x => (t x).symm)
    (fun x y h => d y (.inl x) h.symm)
  obtain ⟨h,q⟩ := Perm.exchange z v k e (fun x => (t x).trans (c x))
    (fun x y => d x (.inr y))
  exact ⟨h*g,fun x => (congrArg (fun i => h • i) (p x)).trans (q x)⟩

end
end DiagramForcing
#print axioms DiagramForcing.Larger.reserve
#print axioms DiagramForcing.reserve.extend
