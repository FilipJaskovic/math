import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.SetMatrices

/-! The second reduction. Closure under the finite-argument
witness functions gives elementarity. Countably many parameters
suffice and the structure need not know it is countable. -/
namespace CountableGround
open DiagramStage.Construction
open HorizontalSuffix (Thin)
open Material (Matrix)
noncomputable section
namespace Hull
variable {X Y I : Type 1} {n : Nat}

variable (r : X → X → Prop)

def restrict (p : X → Prop) (x y : Subtype p) := r x.val y.val

def elementary (p : X → Prop) :=
  ∀ {n} (f : Matrix n) (v : Fin n → Subtype p),
    sat (restrict r p) f v ↔ sat r f (fun i => (v i).val)

variable (z : X)
open Classical in
def witness (f : Matrix (n+1)) (v : Fin n → X) :=
  if h : ∃ x, sat r f (Fin.cases x v) then Classical.choose h else z

def outputs (p : X → Prop) (x : X) :=
  ∃ (n : Nat) (f : Matrix (n+1)) (v : Fin n → Subtype p),
    witness r z f (fun i => (v i).val) = x

theorem up {a : X} {p t : X → Prop} (u : ∀ x, p x → t x) (h : outputs r z p a) :
    outputs r z t a := by
  obtain ⟨n,f,v,k⟩ := h
  exact ⟨n,f,fun i => ⟨(v i).val,u _ (v i).property⟩,k⟩

def shut (p : X → Prop) := ∀ x, outputs r z p x → p x

theorem tv {p : X → Prop} (c : shut r z p) : elementary r p := by
  intro n f v
  induction f with
  | mem => rfl
  | eq => exact ⟨fun h => congrArg Subtype.val h,fun e => Subtype.ext e⟩
  | both _ _ h k => exact and_congr (h v) (k v)
  | neg _ h => exact not_congr (h v)
  | @ex n f h =>
    let w := fun i => (v i).val
    have add (x : Subtype p) : (fun i => (Fin.cases x v i : Subtype p).val) = Fin.cases x.val w := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cases_succ,w]
    constructor
    · rintro ⟨x,t⟩
      have a := (h (Fin.cases x v)).mp t
      rw [add] at a
      exact ⟨_,a⟩
    intro e
    have b : ∃ x, sat r f (Fin.cases x w) := e
    let x : Subtype p := ⟨witness r z f w,c _ ⟨n,f,v,rfl⟩⟩
    refine ⟨x,(h _).mpr ?_⟩
    rw [add]
    change sat r f (Fin.cases (witness r z f w) w)
    rw [witness,dif_pos b]
    exact Classical.choose_spec b


open HorizontalSuffix

theorem few (p : X → Prop) (a : Thin p) : Thin (outputs r z p) := by
  let f (n : Nat) (u : Matrix (n+1) × (Fin n → Subtype p)) :=
    witness r z u.1 (fun i => (u.2 i).val)
  have h (n : Nat) := each (together (matrices (n+1)) (vectors (thinSize a) n)) (f n)
  exact (Thin.seq h).shrink (fun _ ⟨n,g,v,e⟩ => ⟨n,(g,v),e⟩)

theorem stageBound (op : (X → Prop) → X → Prop) (s : X → Prop)
    (v : Fin n → Subtype (Closure.union op s)) :
    ∃ a, ∀ i, Closure.stage op s a (v i).val := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n h =>
    obtain ⟨k,e⟩ := h (fun i => v i.succ)
    obtain ⟨l,q⟩ := (v 0).property
    refine ⟨max k l,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Closure.later _ _ (Nat.le_max_right _ _) q
    | succ i => exact Closure.later _ _ (Nat.le_max_left _ _) (e i)

include z in
theorem countable {s : X → Prop} (a : Thin s) :
    ∃ p, Thin p ∧ (∀ x, s x → p x) ∧ elementary r p := by
  let op := outputs r z
  refine ⟨Closure.union op s,Closure.thin op s a (few r z),fun _ => Closure.start _ _,tv r z ?_⟩
  rintro x ⟨n,f,v,e⟩
  obtain ⟨k,h⟩ := stageBound op s v
  exact ⟨k+1,.inr ⟨n,f,fun i => ⟨_,h i⟩,e⟩⟩

end Hull
end
end CountableGround

#print axioms CountableGround.Hull.countable
