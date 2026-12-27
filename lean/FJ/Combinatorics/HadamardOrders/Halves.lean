import FJ.Combinatorics.HadamardOrders.TriTransfer

/-! Replace two Gram arrays with a common triangular support by their
half-sum and half-difference. Work with the surviving entries directly,
so there is no division in the integer matrix argument. -/
namespace Skew.Opposite
open Poly Tree Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
variable {ι : Type} [Index ι] {b v : Nat} {a : Int}

abbrev ArrayOn (ι : Type) (b v : Nat) :=
  (ι × Bits b) → (ι × Bits b) → Mat (Fin v)

def Gram (P : ArrayOn ι b v) (a : Int) :=
  ∀ i j, total (fun l => P i l * (P j l)ᵀ) =
    if i = j then a •ₘ (1 : Mat (Fin v)) else 0

def Draw (P : ArrayOn ι b v) (i j : ι) (x y : Fin v) (p : Prop) :=
  ∃ t : Tree b, ∀ u w, On (p ∧ act b t u = w) (P (i,u) (j,w) x y)

def Oriented (P : ArrayOn ι b v) :=
  ∀ i j x y, ∃ p q : Prop, Draw P i j x y p ∧ Draw P j i y x q ∧
    (x ≠ y → (p ∧ ¬q) ∨ (¬p ∧ q)) ∧ (x = y → ¬p ∧ ¬q)

abbrev Choice (ι : Type) (v : Nat) := ι → ι → Fin v → Fin v → Bool

structure OppositeSigns (P Q : ArrayOn ι b v) (f : Choice ι v) : Prop where
  graph : ∀ i j x y, Draw P i j x y (x ≠ y)
  reversed : ∀ i j x y, x ≠ y → f i j x y ≠ f j i y x
  signed : ∀ i j x y u w, Q (i,u) (j,w) x y =
    if f i j x y then -P (i,u) (j,w) x y else P (i,u) (j,w) x y

def part (P : ArrayOn ι b v) (f : Choice ι v) (s : Bool) : ArrayOn ι b v :=
  fun i j => ⟨fun x y => if f i.1 j.1 x y = s then P i j x y else 0⟩

def halves (P : ArrayOn ι b v) (f : Choice ι v) : ArrayOn (Bool × ι) b v :=
  fun i j => part P f (i.1.1 ^^ j.1.1) (i.1.2,i.2) (j.1.2,j.2)

variable {P Q : ArrayOn ι b v} {f : Choice ι v}

theorem part_draw (h : OppositeSigns P Q f) (i j : Bool × ι) (x y : Fin v) :
    Draw (halves P f) i j x y (x ≠ y ∧ f i.2 j.2 x y = (i.1 ^^ j.1)) := by
  obtain ⟨t,g⟩ := h.graph i.2 j.2 x y
  refine ⟨t, fun u w => ?_⟩
  change On _ (if f i.2 j.2 x y = (i.1 ^^ j.1) then P (i.2,u) (j.2,w) x y else 0)
  split
  · exact (g u w).change (by grind)
  · simp only [On]; grind

theorem halves_oriented (h : OppositeSigns P Q f) : Oriented (halves P f) := by
  intro i j x y
  refine ⟨_,_,part_draw h i j x y,part_draw h j i y x,?_,by grind⟩
  intro ne
  have g := h.reversed i.2 j.2 x y ne
  rw [Bool.xor_comm i.1 j.1]
  cases e : f i.2 j.2 x y <;> cases d : f j.2 i.2 y x <;>
    cases u : (j.1 ^^ i.1) <;> simp [ne,Ne.symm ne] <;> grind

theorem parts_add (h : OppositeSigns P Q f) (i j : ι × Bits b) :
    P i j = part P f false i j + part P f true i j ∧
    Q i j = part P f false i j + -(part P f true i j) := by
  rcases i with ⟨i,u⟩; rcases j with ⟨j,w⟩
  constructor <;> ext x y <;> simp only [add_at,neg_at,part,h.signed] <;> split <;> simp_all

theorem dot_parts (h : OppositeSigns P Q f) (i j l : ι × Bits b) (s t : Bool) :
    2 •ₘ (part P f (s ^^ false) i l * (part P f (t ^^ false) j l)ᵀ +
           part P f (s ^^ true) i l * (part P f (t ^^ true) j l)ᵀ) =
    P i l * (P j l)ᵀ + (if s = t then Q i l * (Q j l)ᵀ else -(Q i l * (Q j l)ᵀ)) := by
  rw [(parts_add h i l).1,(parts_add h i l).2,(parts_add h j l).1,(parts_add h j l).2]
  cases s <;> cases t <;>
    simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,tr_add,tr_neg,
      add_mul,mul_add,mul_neg,neg_mul] <;> ext <;> simp <;> omega

theorem halves_gram (h : OppositeSigns P Q f) (g : Gram P a) (l : Gram Q a) :
    Gram (halves P f) a := by
  intro ⟨⟨s,i⟩,u⟩ ⟨⟨t,j⟩,w⟩
  apply Growth.cancel (n:=2) (by decide)
  rw [total_pair]
  simp only [total_pair (β:=Bool) (γ:=ι),total_bool,halves]
  have z (m : Bool) : (total fun x : ι => total fun c : Bits b =>
      part P f (s ^^ m) (i,u) (x,c) * (part P f (t ^^ m) (j,w) (x,c))ᵀ) =
      total (fun x : ι × Bits b =>
      part P f (s ^^ m) (i,u) x * (part P f (t ^^ m) (j,w) x)ᵀ) :=
    by rw [total_pair (β:=ι) (γ:=Bits b)]
  rw [z,z,← total_add,← total_scale]
  simp only [dot_parts h]
  by_cases e : s = t
  · subst t
    simp only [↓reduceIte,total_add,g _ _,l _ _]
    ext x y; simp; omega
  · simp only [if_neg e,total_add,← Masks.neg_total,g _ _,l _ _]
    ext x y; simp [e]; omega

end Skew.Opposite
