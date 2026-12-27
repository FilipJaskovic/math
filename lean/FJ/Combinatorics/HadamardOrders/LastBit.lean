import FJ.Combinatorics.HadamardOrders.TriProduct

/-! Any nonempty triangular block is paired on its last bit. -/
namespace Skew.Tree
variable {n : Nat}

def lastBit : (n : Nat) → Bits n → Bool → Bits (n+1)
  | 0, _, p => (p,())
  | n+1, (i,x), p => (i,lastBit n x p)

def splitBit : (n : Nat) → Bits (n+1) → Bool × Bits n
  | 0, (p,_) => (p,())
  | n+1, (i,x) =>
    let z := splitBit n x
    (z.1,i,z.2)

theorem split_last (n : Nat) (x : Bits n) (p : Bool) :
    splitBit n (lastBit n x p) = (p,x) := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨i,x⟩
    simp [lastBit,splitBit,ih] <;> rfl

theorem last_split (n : Nat) (x : Bits (n+1)) :
    lastBit n (splitBit n x).2 (splitBit n x).1 = x := by
  induction n with
  | zero => rcases x with ⟨p,z⟩; cases z; rfl
  | succ n ih =>
    rcases x with ⟨i,x⟩
    simp [lastBit,splitBit,ih] <;> rfl

theorem last_iff (x y : Bits n) (p q : Bool) :
    lastBit n x p = lastBit n y q ↔ q = p ∧ y = x := by
  constructor
  · intro e
    have h := congrArg (splitBit n) e.symm
    rwa [split_last,split_last,Prod.mk.injEq] at h
  · rintro ⟨rfl,rfl⟩; rfl

theorem decompose (n : Nat) (p : Tree (n+1)) :
    ∃ (q : Tree n) (e : Bits n → Bool), ∀ x i,
      act (n+1) p (lastBit n x i) = lastBit n (act n q x) (i ^^ e x) := by
  induction n with
  | zero =>
    rcases p with ⟨a,f⟩
    exact ⟨(),fun _ => a,fun _ _ => rfl⟩
  | succ n ih =>
    rcases p with ⟨a,f⟩
    obtain ⟨q,e,h⟩ := ih (f false)
    obtain ⟨r,d,g⟩ := ih (f true)
    refine ⟨(a,fun j => if j then r else q),fun (j,x) => if j then d x else e x,
      fun ⟨j,x⟩ i => ?_⟩
    cases j <;> simp [act,lastBit,h,g] <;> rfl

theorem assemble (n : Nat) (q : Tree n) (e : Bits n → Bool) :
    ∃ p : Tree (n+1), ∀ x i, act (n+1) p (lastBit n x i) =
      lastBit n (act n q x) (i ^^ e x) := by
  induction n with
  | zero =>
    refine ⟨(e (),fun _ => ()),fun x i => ?_⟩
    cases x; rfl
  | succ n ih =>
    rcases q with ⟨a,f⟩
    obtain ⟨p,h⟩ := ih (f false) (fun x => e (false,x))
    obtain ⟨r,g⟩ := ih (f true) (fun x => e (true,x))
    refine ⟨(a,fun j => if j then r else p),fun ⟨j,x⟩ i => ?_⟩
    cases j <;> simp [act,lastBit,h,g] <;> rfl

end Skew.Tree

namespace Skew.Poly
open Tree
variable {n : Nat}

def move (n : Nat) : Coord (Bits n) → Bool × Bits (n+1)
  | (c,i,x) => (c,lastBit n x i)

def placeLast (n : Nat) : Bool × Bits (n+1) → Coord (Bits n)
  | (c,x) => (c,splitBit n x)

theorem move_unique (n : Nat) (w : Bool × Bits (n+1)) :
    ∃ x, ∀ t, move n t = w ↔ t = x := by
  rcases w with ⟨c,x⟩
  refine ⟨placeLast n (c,x),fun ⟨d,i,y⟩ => ?_⟩
  simp only [move,placeLast,Prod.mk.injEq]
  constructor
  · rintro ⟨e,g⟩; rw [← g,split_last]; exact ⟨e,rfl⟩
  · rintro ⟨e,g⟩
    have p := congrArg (fun z : Bool × Bits n => lastBit n z.2 z.1) g
    exact ⟨e,p.trans (last_split n x)⟩

theorem placeLast_unique (n : Nat) (w : Coord (Bits n)) :
    ∃ x, ∀ t, placeLast n t = w ↔ t = x := by
  rcases w with ⟨c,i,x⟩
  refine ⟨move n (c,i,x),fun ⟨d,y⟩ => ?_⟩
  simp only [move,placeLast,Prod.mk.injEq]
  constructor
  · rintro ⟨e,g⟩; rw [← last_split n y,g]; exact ⟨e,rfl⟩
  · rintro ⟨e,g⟩; rw [g,split_last]; exact ⟨e,rfl⟩

def Last (n : Nat) (M : Coeff (Bits n)) :=
  ∀ c d, ∃ t : Tree n, ∀ x, ∃ a : Bool, ∀ p q z,
    On (q = (p ^^ a) ∧ z = act n t x) (M (c,p,x) (d,q,z))

theorem Ordered.last {M : A (Bits (n+1))} (P : Ordered (n+1) M) :
    Last n (change (move n) M) := by
  intro c d
  obtain ⟨t,h⟩ := P c d
  obtain ⟨s,e,g⟩ := decompose n t
  refine ⟨s,fun x => ⟨e x,fun p q z => ?_⟩⟩
  exact (h (lastBit n x p) (lastBit n z q)).change (by rw [g,last_iff])

theorem Last.matching {M : Coeff (Bits n)} (P : Last n M) : Matching M := by
  intro c d x
  obtain ⟨t,h⟩ := P c d
  exact ⟨act n t x,h x⟩

theorem Last.ordered {M : Coeff (Bits n)} (P : Last n M) :
    Ordered (n+1) (change (placeLast n) M) := by
  intro c d
  obtain ⟨t,h⟩ := P c d
  let e := fun x => Classical.choose (h x)
  obtain ⟨s,g⟩ := assemble n t e
  refine ⟨s,fun x y => ?_⟩
  rw [← last_split n x,← last_split n y,g]
  simp only [change,placeLast,split_last,last_iff]
  exact Classical.choose_spec (h _) _ _ _

end Skew.Poly
