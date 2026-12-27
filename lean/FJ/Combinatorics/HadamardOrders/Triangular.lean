import FJ.Combinatorics.HadamardOrders.Rules

/-! A triangular permutation is a binary tree of translations. The branch
is chosen by the current input bit. The empty tree acts on the empty word. -/
namespace Skew
open Poly

def Tree : Nat → Type
  | 0 => Unit
  | n+1 => Bool × (Bool → Tree n)

namespace Tree
variable {n m : Nat}

def act : (n : Nat) → Tree n → Bits n → Bits n
  | 0, _, _ => ()
  | n+1, (a,f), (c,x) => (c ^^ a, act n (f c) x)

def idTree : (n : Nat) → Tree n
  | 0 => ()
  | n+1 => (false,fun _ => idTree n)

theorem identity (n : Nat) (x : Bits n) : act n (idTree n) x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => rcases x with ⟨c,x⟩; simp [idTree,act,ih]; rfl

def comp : (n : Nat) → Tree n → Tree n → Tree n
  | 0, _, _ => ()
  | n+1, (a,f), (b,g) => (a ^^ b,fun c => comp n (f c) (g (c ^^ a)))

theorem compose (n : Nat) (p q : Tree n) (x : Bits n) :
    act n (comp n p q) x = act n q (act n p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨c,x⟩
    rcases p with ⟨a,f⟩
    rcases q with ⟨b,g⟩
    simp only [act,comp,ih]
    cases a <;> cases b <;> cases c <;> rfl

def inv : (n : Nat) → Tree n → Tree n
  | 0, _ => ()
  | n+1, (a,f) => (a,fun c => inv n (f (c ^^ a)))

theorem inverse (n : Nat) (p : Tree n) (x y : Bits n) :
    act n p x = y ↔ act n (inv n p) y = x := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    rcases x with ⟨c,x⟩
    rcases y with ⟨d,y⟩
    rcases p with ⟨a,f⟩
    change ((c ^^ a,act n (f c) x) : Bool × Bits n) = (d,y) ↔
      ((d ^^ a,act n (inv n (f (d ^^ a))) y) : Bool × Bits n) = (c,x)
    cases c <;> cases a <;> cases d <;> simp <;> apply ih

/-- On a fixed prefix, choose a triangular continuation depending on that input. -/
def append : (n : Nat) → Bits n → Bits m → Bits (m+n)
  | 0, _, y => y
  | n+1, (c,x), y => (c,append n x y)

def parts : (n : Nat) → Bits (m+n) → Bits n × Bits m
  | 0, y => ((),y)
  | n+1, (c,z) =>
    let w := parts n z
    ((c,w.1),w.2)

theorem parts_append (n : Nat) (x : Bits n) (y : Bits m) :
    parts (m:=m) n (append n x y) = (x,y) := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨c,x⟩
    simp [parts,append,ih] <;> rfl

theorem append_parts (n : Nat) (z : Bits (m+n)) :
    append n (parts (m:=m) n z).1 (parts (m:=m) n z).2 = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases z with ⟨c,z⟩
    simp [parts,append,ih] <;> rfl

theorem parts_unique (n : Nat) (w : Bits n × Bits m) :
    ∃ z, ∀ t, parts (m:=m) n t = w ↔ t = z := by
  refine ⟨append n w.1 w.2, fun t => ⟨fun e => ?_,fun e => ?_⟩⟩
  · rw [← e,append_parts]
  · rw [e,parts_append]

def extend : (n : Nat) → Tree n → (Bits n → Tree m) → Tree (m+n)
  | 0, _, g => g ()
  | n+1, (a,f), g => (a,fun c => extend n (f c) (fun x => g (c,x)))

theorem extend_act (n : Nat) (p : Tree n) (g : Bits n → Tree m)
    (x : Bits n) (y : Bits m) :
    act (m+n) (extend n p g) (append n x y) =
    append n (act n p x) (act m (g x) y) := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨c,x⟩
    rcases p with ⟨a,f⟩
    simp [act,extend,append,ih]; rfl

end Tree

def Tri (n : Nat) (M : Bits n → Bits n → Int) :=
  ∃ p : Tree n, ∀ x y, On (Tree.act n p x = y) (M x y)

namespace Tri
open Tree
variable {n : Nat} {f g : Bits n → Bits n → Int}

theorem transpose (e : Tri n f) : Tri n (fun x y => f y x) := by
  obtain ⟨p,h⟩ := e
  exact ⟨inv n p,fun x y => (h y x).change (inverse n p y x)⟩

theorem signs (h : Tri n f) (s : ∀ x y, Sign (g x y)) :
    Tri n (fun x y => g x y * f x y) := by
  obtain ⟨p,e⟩ := h
  exact ⟨p,fun x y => (e x y).scale (s x y)⟩

theorem neg (h : Tri n f) : Tri n (fun x y => -f x y) := by
  obtain ⟨p,e⟩ := h
  exact ⟨p,fun x y => (e x y).neg⟩

end Tri

namespace Poly
variable {n h : Nat}

def Ordered (n : Nat) (M : A (Bits n)) :=
  ∀ c d, Tri n (fun x y => M (c,x) (d,y))

theorem Ordered.transpose {M : A (Bits n)} (e : Ordered n M) :
    Ordered n Mᵀ := fun c d => (e d c).transpose

theorem Ordered.hits {M : A (Bits n)} (e : Ordered n M) : Hits M := by
  intro c d x
  obtain ⟨p,v⟩ := e c d
  exact ⟨Tree.act n p x,fun y => (v x y).change eq_comm⟩

end Poly
end Skew
