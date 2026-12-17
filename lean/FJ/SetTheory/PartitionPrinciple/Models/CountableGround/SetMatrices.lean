import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FirstArray

/-! Pure membership formulas for elementary substructures.
The same finite syntax is used for the output fragments. -/
namespace CountableGround
open DiagramStage.Construction
open HorizontalSuffix (Thin)
open Material (Matrix)
noncomputable section
namespace Hull
variable {X Y I : Type 1} {n : Nat}

universe u
def sat {V : Type u} (r : V → V → Prop) :
    {n : Nat} → Matrix n → (Fin n → V) → Prop
  | _,.mem i j,v => r (v i) (v j)
  | _,.eq i j,v => v i = v j
  | _,.both f g,v => sat r f v ∧ sat r g v
  | _,.neg f,v => ¬sat r f v
  | _,.ex f,v => ∃ a, sat r f (Fin.cases a v)

theorem material {V : Type 2} [Material.Language V] (f : Matrix n) (v : Fin n → V) :
    sat (fun x y : V => x ∈ y) f v ↔ f.eval v := by
  induction f with
  | mem => rfl
  | eq => rfl
  | both _ _ h k => exact and_congr (h v) (k v)
  | neg _ h => exact not_congr (h v)
  | ex _ h => exact exists_congr (fun a => h (Fin.cases a v))

def tag (i j : Nat) := Classical.choose pairingNat.pairs (i,j)

theorem tagEq {i j r s : Nat} (h : tag i j = tag r s) : i = r ∧ j = s :=
  Prod.mk.inj (Classical.choose_spec pairingNat.pairs h)

def code : {n : Nat} → Matrix n → Nat
  | _,.mem i j => tag 0 (tag i.val j.val)
  | _,.eq i j => tag 1 (tag i.val j.val)
  | _,.both f g => tag 2 (tag (code f) (code g))
  | _,.neg f => tag 3 (code f)
  | _,.ex f => tag 4 (code f)

theorem combine {A B C : Type _} (f : A → B → C) {a x b y} (h : a = x) (k : b = y) :
    f a b = f x y := by rw [h,k]

theorem inject (f g : Matrix n) (h : code f = code g) : f = g := by
  induction f with
  | mem i j =>
    cases g <;> have k := tagEq h <;> try cases k.1
    exact combine Matrix.mem (Fin.ext (tagEq k.2).1) (Fin.ext (tagEq k.2).2)
  | eq i j =>
    cases g <;> have k := tagEq h <;> try cases k.1
    exact combine Matrix.eq (Fin.ext (tagEq k.2).1) (Fin.ext (tagEq k.2).2)
  | both f f₂ a b =>
    cases g <;> have k := tagEq h <;> try cases k.1
    exact combine Matrix.both (a _ (tagEq k.2).1) (b _ (tagEq k.2).2)
  | neg _ a =>
    cases g <;> have k := tagEq h <;> try cases k.1
    exact congrArg Matrix.neg (a _ k.2)
  | ex _ a =>
    cases g <;> have k := tagEq h <;> try cases k.1
    exact congrArg Matrix.ex (a _ k.2)


theorem matrices (n : Nat) : Size Nat (Matrix n) := ⟨code,fun _ _ => inject _ _⟩

theorem together (s : Size Nat X) (t : Size Nat Y) : Size Nat (X × Y) := by
  obtain ⟨f,h⟩ := s
  obtain ⟨g,k⟩ := t
  exact pairingNat.pairs.via (fun x => (f x.1,g x.2))
    (fun _ _ e => Prod.ext (h (Prod.mk.inj e).1) (k (Prod.mk.inj e).2))

theorem vectors (s : Size Nat X) (n : Nat) : Size Nat (Fin n → X) := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ _ => funext fun i => Fin.elim0 i⟩
  | succ n k =>
    refine (together s k).via (fun v => (v 0,fun i => v i.succ)) ?_
    intro v w e
    funext i
    cases i using Fin.cases with
    | zero => exact (Prod.mk.inj e).1
    | succ i => exact congrFun (Prod.mk.inj e).2 i

theorem thinSize {p : X → Prop} (h : Thin p) : Size Nat (Subtype p) := by
  obtain ⟨f,e⟩ := h
  refine ⟨fun x => Classical.choose (e x.val x.property),?_⟩
  intro x y k
  have l := Classical.choose_spec (e x.val x.property)
  dsimp only at k
  rw [k,Classical.choose_spec (e y.val y.property)] at l
  exact Subtype.ext (Option.some.inj l).symm

theorem each (s : Size Nat X) (t : X → Y) :
    Thin (fun y => ∃ x, t x = y) :=
  ((Task.short s).image t).shrink (fun _ ⟨x,h⟩ => ⟨x,trivial,h.symm⟩)

end Hull
end
end CountableGround
#print axioms CountableGround.Hull.matrices
