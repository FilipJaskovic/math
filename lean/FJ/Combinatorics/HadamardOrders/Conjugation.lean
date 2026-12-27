import FJ.Combinatorics.HadamardOrders.Paley

/-! The two orbits use representatives gamma^(2i+e). A wrap by
gamma^(2L) contributes -1. Conjugation on these representatives
determines a signed reversal, including the two endpoints. -/
namespace Skew.Band
open Index Poly Numbering
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

variable {L r b : Nat}

abbrev Point (L : Nat) := Bool × Fin L

def wrap (x : Fin L) : Int := if x.val+1 = L then -1 else 1

def advance (x : Point L) : Point L := (x.1,Quartic.next x.2)
def wrapAt (x : Point L) := wrap x.2

def invert (x : Point L) : Point L :=
  (x.1,⟨if x.1 then L-1-x.2.val else if x.2.val = 0 then 0 else L-x.2.val,
     by have h := x.2.isLt; split <;> (try split) <;> omega⟩)

def twist (x : Point L) : Int := if x.1 then 1 else if x.2.val = 0 then 1 else -1

def S (L : Nat) := mono (Quartic.next (L:=L)) wrap
def J (L : Nat) := mono (invert (L:=L)) twist

theorem wrap_sign (x : Fin L) : Sign (wrap x) := by
  unfold wrap Sign; split <;> simp

theorem twist_sign (x : Point L) : Sign (twist x) := by
  unfold twist Sign; split <;> simp <;> omega

theorem invert_twice (x : Point L) : invert (invert x) = x ∧ twist (invert x) = twist x := by
  rcases x with ⟨i,x⟩
  cases i <;> simp [invert,twist,Fin.ext_iff] <;> (repeat' first | split | apply And.intro | omega | decide)

theorem invert_unique : Unique (invert (L:=L)) :=
  Unique.inv _ invert (fun x => (invert_twice x).1) (fun x => (invert_twice x).1)

theorem advance_unique : Unique (advance (L:=L)) := by
  rintro ⟨i,x⟩
  obtain ⟨y,g⟩ := next_unique x
  exact ⟨(i,y),fun t => by simp [advance,g,Prod.ext_iff]⟩

theorem reverse_step (x : Point L) :
    advance (invert (advance x)) = invert x ∧
    twist (advance x) * twist x * wrapAt (invert (advance x)) = wrapAt x := by
  rcases x with ⟨i,x⟩
  cases i <;> simp [advance,Quartic.next,invert,twist,wrapAt,wrap,Fin.ext_iff] <;>
    (repeat' first | split | apply And.intro | omega | decide)

theorem S_step : Step (S L) := by
  intro i j
  by_cases a : Quartic.next i = j
  · simp [On,a,S,mono,wrap_sign]
  · simp [On,S,mono,a]

theorem S_expand : ((1 : Mat Bool) ⊗ S L) = mono advance wrapAt := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j <;> simp [e,advance,S,mono,wrapAt]

theorem J_symm : (J L)ᵀ = J L := by
  ext x y
  by_cases e : invert x = y
  · subst y; simp [J,mono,(invert_twice x).1,(invert_twice x).2]
  · have v : invert y ≠ x := by
      intro q; exact e (by rw [← q,(invert_twice y).1])
    simp [J,mono,e,v]

theorem J_reverse :
    J L * (1 ⊗ S L) = (1 ⊗ (S L)ᵀ) * J L := by
  have d : ((1 : Mat Bool) ⊗ (S L)ᵀ) = (1 ⊗ S L)ᵀ := by simp
  rw [d,S_expand]
  apply mono_rule invert_unique twist_sign
  intro i j
  by_cases e : advance j = i
  · subst i; simp [mono,(reverse_step j).1,(reverse_step j).2]
  · have a : advance (invert i) ≠ invert j := by
      intro t
      obtain ⟨x,g⟩ := advance_unique i
      have v := (g x).mpr rfl
      rw [← v,(reverse_step x).1] at t
      exact e (by rw [← (invert_unique.eq _ _).mp t,v])
    simp [mono,e,a]

/-- Character identities for the projective representatives. A
multiplication by gamma^2 has square determinant, whereas conjugation
has nonsquare determinant. -/
structure Projective (C : Mat (Point L)) : Prop extends Quadratic C where
  rotation : ∀ i j, wrapAt i * wrapAt j * C (advance i) (advance j) = C i j
  conjugate : ∀ i j, twist i * twist j * C (invert i) (invert j) = -C i j

theorem Projective.mirror {C : Mat (Point L)} (p : Projective C) :
    Full ((1+C)*J L) ∧ Mirror (S L) ((1+C)*J L) (2*L) := by
  obtain ⟨f,h⟩ := p.toQuadratic.paley
  have g : Norm (J L) 1 := mono_norm invert_unique twist_sign
  have c : J L * C = -C * J L := mono_rule invert_unique twist_sign p.conjugate
  have a : ((1 : Mat Bool) ⊗ S L) * C = C * (1 ⊗ S L) := by
    rw [S_expand]
    exact mono_rule advance_unique (fun x => wrap_sign x.2) p.rotation
  have z : Cᵀ = -C := Mat.ext p.minus
  have d : C * (1 ⊗ (S L)ᵀ) = (1 ⊗ (S L)ᵀ) * C := by
    have d := congrArg tr a
    simp only [tr_mul,tr_tensor,tr_one,z,neg_mul,mul_neg] at d
    simpa using congrArg Neg.neg d
  refine ⟨?_,S_step.normal,?_,?_,?_⟩
  · rw [← J_symm]
    exact mono_full invert twist_sign f
  · rw [tr_mul,J_symm,tr_add,tr_one,z,mul_add,add_mul,mul_one,one_mul,mul_neg,c,neg_mul]
    simp
  · have t := h.prod g
    simp only [size_prod,show size Bool = 2 from rfl,size_fin,Int.natCast_mul,
      Int.mul_one] at t
    exact t
  · rw [assoc,J_reverse,← assoc,add_mul,one_mul,d,← assoc,mul_add,mul_one]

theorem from_projective {C : Mat (Point L)} {p : Bool}
    (l : 0 < L) (a : r ≤ L) (d : Projective C) (z : Derives p (b+1) r) :
    ∃ M : Mat (Point L × PanelIndex (Bits b)),
      Label M (area r) (512*2^b*((L:Int)+r)) :=
  from_rules l a S_step d.mirror.1 d.mirror.2 z

end Skew.Band
