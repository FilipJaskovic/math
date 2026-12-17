import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadPairs

/-! Interpret exactly a prescribed stock of names. The quotient
identifies names with equal values. Only the two elementary closure
properties of the stock below are needed to read every name, without
selecting a representative of each equivalence class. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}

structure Shelf (C : Type 1) where
  old : Name C → Prop
  below : ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C},
    old (node ι s x) → ∀ i, old (x i)
  fork : ∀ {x y}, old x → old y → old (both none x y)

namespace Shelf
variable (S : Shelf C) (on : C → Prop)

def iso : Setoid (Subtype S.old) where
  r a b := val on a.val ≈ₜ val on b.val
  iseqv := ⟨fun _ => Eqv.refl _,fun h => h.symm,fun h k => h.trans k⟩

def World := Quotient (S.iso on)

variable {S on}

def obj (on : C → Prop) {x : Name C} (h : S.old x) : World S on :=
  Quotient.mk (S.iso on) ⟨x,h⟩

theorem byName {p : S.World on → Prop} (w : S.World on)
    (m : ∀ x, ∀ h : S.old x, p (obj on h)) : p w :=
  Quotient.inductionOn (s:=S.iso on) w (fun a => m a.val a.property)

variable {x y : Name C}
theorem same (h : S.old x) (k : S.old y) :
    obj on h = obj on k ↔ val on x ≈ₜ val on y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

def belongs (a b : S.World on) : Prop :=
  Quotient.liftOn₂ (s₁:=S.iso on) (s₂:=S.iso on) a b
    (fun x y => Member (val on y.val) (val on x.val))
    (fun _ _ _ _ r t => propext ⟨Member.respects t r,Member.respects (Eqv.symm t) (Eqv.symm r)⟩)

def two (a b : S.World on) : S.World on :=
  Quotient.liftOn₂ (s₁:=S.iso on) (s₂:=S.iso on) a b
    (fun x y => obj on (S.fork x.property y.property))
    (fun _ _ _ _ r t => (same _ _).mpr
      (val_both.trans ((both_match r t).trans val_both.symm)))

theorem hasTwo (a b z : S.World on) :
    belongs (two a b) z ↔ z = a ∨ z = b := by
  induction a using byName with | m x h =>
  induction b using byName with | m y k =>
  induction z using byName with | m t u =>
  change Member (val on t) (val on (both none x y)) ↔ _
  rw [same,same]
  constructor
  · intro v
    obtain ⟨i,f⟩ := Member.respects (Eqv.refl _) val_both v
    cases i
    · exact .inl f
    exact .inr f
  intro v
  apply Member.respects (Eqv.refl _) val_both.symm
  rcases v with d|e
  · exact ⟨.lo,d⟩
  exact ⟨.hi,e⟩

def ordered (a b : S.World on) := two (two a a) (two a b)

theorem ordered_obj (h : S.old x) (k : S.old y) :
    ordered (obj on h) (obj on k) =
      obj on (S.fork (S.fork h h) (S.fork h k)) := rfl

theorem components {a b s t : S.World on} (e : ordered a b = ordered s t) :
    a = s ∧ b = t := by
  induction a using byName with | m x h =>
  induction b using byName with | m y k =>
  induction s using byName with | m u l =>
  induction t using byName with | m v r =>
  rw [ordered_obj,ordered_obj,same] at e
  change val on (pair none x y) ≈ₜ val on (pair none u v) at e
  rw [same,same]
  exact pair_inj (val_pair.symm.trans (e.trans val_pair))

instance : Material.Language (S.World on) where
  mem := belongs
  pair := ordered
  pair_eq := components

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.components
