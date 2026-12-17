import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.AfterArray

/-! A countable cone on a retained part of a possibly much larger
placement order. Only density on the retained part is needed. -/
namespace CountableGround
open DiagramForcing LocalClasses
open DiagramStage.Construction
open LiftedProbe (Order)
open Closure (Bound)
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} {D I A : Type 1} [Order D]

namespace Event

structure Post (u : D → Prop) where
  val : D
  active : u val

variable {b : D → Prop}

instance : Order (Post b) where
  le x y := x.val ≤ y.val
  rfl := Order.rfl
  trans := Order.trans
  antisymm := by
    rintro ⟨x,h⟩ ⟨y,w⟩ a c
    have r : x = y := Order.antisymm a c
    subst y
    rfl

def expanded (d : Cone (Post b)) : Cone D where
  seen r := ∃ k : b r, d.seen ⟨r,k⟩
  common := by
    rintro x y ⟨h,g⟩ ⟨k,l⟩
    obtain ⟨w,z,u,v⟩ := d.common _ _ g l
    exact ⟨w.val,⟨w.active,z⟩,u,v⟩

def denseOn (b E : D → Prop) :=
  ∀ r, b r → ∃ t, r ≤ t ∧ b t ∧ E t

def Late (b : D → Prop) (p : X → Prop) (P : (X → Prop) → Cone D → Prop) :=
  After p (fun a d => P a (expanded (b:=b) d))

namespace Late
variable {p : X → Prop} {P Q : (X → Prop) → Cone D → Prop}

theorem map (h : Late b p P) (f : ∀ a d, P a d → Q a d) : Late b p Q :=
  After.map h (fun a _ => f a _)

theorem and (g : Late b p P) (h : Late b p Q) :
    Late b p (fun a d => P a d ∧ Q a d) :=
  After.and g h

theorem fixed (h : ∀ a d, P a d) : Late b p P :=
  After.fixed fun a _ => h a _

theorem get {x : X} (h : p x) : Late b p (fun a _ => a x) := After.get h

theorem all {T : Y → (X → Prop) → Cone D → Prop}
    (s : Bound Nat Y) (h : ∀ i, Late b p (T i)) :
    Late b p (fun a d => ∀ i, T i a d) := After.all s h

theorem one {T : X → (X → Prop) → Cone D → Prop}
    (h : ∀ x, p x → Late b p (T x)) :
    Late b p (fun a d => ∀ x, a x → T x a d) := After.one h

theorem seen {T : D → (X → Prop) → Cone D → Prop}
    (h : ∀ r, b r → Late b p (T r)) :
    Late b p (fun a d => ∀ r, d.seen r → T r a d) :=
  After.map (After.seen (fun r : Post b => h r.val r.active))
    (fun _ _ t r ⟨k,v⟩ => t ⟨r,k⟩ v)

theorem nonempty : Late b p (fun _ d => ∃ r : D, d.seen r) :=
  After.map After.nonempty fun _ _ ⟨t,f⟩ => ⟨_,t.active,f⟩

theorem hit {E : D → Prop} (h : denseOn b E) :
    Late b p (fun _ d => ∃ r, d.seen r ∧ E r) := by
  have g : dense (fun r : Post b => E r.val) := by
    intro r
    obtain ⟨t,l,u,e⟩ := h r.val r.active
    exact ⟨⟨t,u⟩,l,e⟩
  exact After.map (After.hit g) fun _ _ ⟨r,t,w⟩ => ⟨_,⟨r.active,t⟩,w⟩

theorem sample {r : D} (k : b r) (h : Late b p P) :
    ∃ (a : X → Prop) (d : Cone D), Bound Nat (Subtype a) ∧ d.seen r ∧ P a d := by
  obtain ⟨a,d,g,v,w⟩ := After.sample (Post.mk r k) h
  exact ⟨a,expanded d,g,⟨k,v⟩,w⟩

end Late

end Event
end
end CountableGround
