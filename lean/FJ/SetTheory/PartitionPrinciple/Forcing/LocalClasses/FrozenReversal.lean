import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.TokenChange

/-!
The entire comparison at the diagram stage, for precomputed relations.
All five graphs are inputs. The only selection operation in this file
is on a wellordered set in the case of an old supported subset.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

open DiagramForcing.Ground
open Tokens

def rowsAt (d : Cone D) (E : D → W → Z → Prop) (w : W) (z : Z) :=
  ∃ r, d.seen r ∧ E r w z

theorem unionGraph {X : D → W → Prop} {Y : D → Z → Prop}
    (d : Cone D) {E : D → W → Z → Prop} (h : Checked (simple X) (simple Y) E) :
    Assemble.Injects (unionAt d X) (unionAt d Y) (rowsAt d E) := by
  have b : Checked.value E (identity X d) (identity Y d) = rowsAt d E := by
    funext i j
    apply propext
    constructor
    · rintro ⟨r,w,z,t,a,l,m⟩
      change w = i at l
      change z = j at m
      exact ⟨r,t,l ▸ m ▸ a⟩
    rintro ⟨r,t,a⟩
    exact ⟨r,i,j,t,a,rfl,rfl⟩
  rw [← b]
  exact Checked.injects E (identity X d) (identity Y d) h

namespace Language

variable (L : Language D I W) {d : Cone D}

def byClass (d : Cone D) (E : D → W → I → Prop) (y : I → Prop) (i : I) :=
  ∃ r w, d.seen r ∧ E r w i ∧ L.contains d w = y

theorem classGraph (g : L.meets d) {X : D → I → Prop} {E : D → W → I → Prop}
    (h : Checked L.tokens (simple X) E) :
    Assemble.Injects (L.quotient d) (unionAt d X) (L.byClass d E) := by
  have b : Checked.value E (L.interpretation g) (identity X d) = L.byClass d E := by
    funext y i
    apply propext
    constructor
    · rintro ⟨r,w,z,t,a,l,m⟩
      change z = i at m
      exact ⟨r,w,t,m ▸ a,l⟩
    rintro ⟨r,w,t,a,l⟩
    exact ⟨r,w,i,t,a,l,rfl⟩
  rw [← b]
  exact Checked.injects E (L.interpretation g) (identity X d) h

abbrev DoubleAt (I : Type 1) := Packet DiagramForcing.Two PUnit.{2} I

structure Four (D I W : Type 1) where
  lowOut : D → W → I → Prop
  lowIn : D → I → I → Prop
  highOut : D → W → I → Prop
  highIn : D → DoubleAt I → I → Prop

/-- These statements are bounded in the old sets of placements and tokens. -/
def casesAt (small : I → Prop) (P O : D → I → Prop) (c : Four D I W) :=
  (∀ r i, L.domain r i → small i) ∨
  (Checked L.tokens (simple P) c.lowOut ∧
    Checked (simple P) (simple L.domain) c.lowIn) ∨
  (Checked L.tokens (simple fun r i => P r i ∨ O r i) c.highOut ∧
    Checked (simple fun r => Assemble.twoCopies (O r)) (simple L.domain) c.highIn)

variable {small : I → Prop} {P O : D → I → Prop} {c : Four D I W}

theorem two (d : Cone D) (O : D → I → Prop) :
    unionAt d (fun r => Assemble.twoCopies (O r)) = Assemble.twoCopies (unionAt d O) := by
  funext x
  apply propext
  constructor
  · rintro ⟨r,t,a⟩ n
    exact ⟨r,t,a n⟩
  intro a
  obtain ⟨r,t,b⟩ := a PUnit.unit
  exact ⟨r,t,fun ⟨⟩ => b⟩

theorem either (d : Cone D) (P O : D → I → Prop) :
    unionAt d (fun r i => P r i ∨ O r i) = fun i => unionAt d P i ∨ unionAt d O i := by
  funext i
  apply propext
  constructor
  · rintro ⟨r,t,a|a⟩
    · exact .inl ⟨r,t,a⟩
    exact .inr ⟨r,t,a⟩
  rintro (⟨r,t,a⟩|⟨r,t,a⟩)
  · exact ⟨r,t,.inl a⟩
  exact ⟨r,t,.inr a⟩

theorem reverseAt {M : Type 1} (pick : Test.Pick M)
    (code : ∀ i, small i → M)
    (separates : ∀ i j h k, code i h = code j k → i = j)
    (g : L.meets d) (y : L.casesAt small P O c)
    (disj : ∀ i, unionAt d O i → ¬unionAt d P i)
    {inc : I → I → Prop} (room : Assemble.Injects (unionAt d P) (unionAt d O) inc) :
    ∃ j, Assemble.Injects (L.quotient d) (L.set d) j := by
  rcases y with a|⟨a,b⟩|⟨a,b⟩
  · have m : ∀ i, L.set d i → small i := by
      rintro i ⟨r,_,z⟩
      exact a r i z
    exact Assemble.selectByCode pick _ (fun i => L.contains d (L.row i))
      (fun i z => code i (m i z)) (fun i j _ _ => separates i j _ _)
  · exact ⟨_,(L.classGraph g a).comp (unionGraph d b)⟩
  have x := L.classGraph g a
  have z := unionGraph d b
  rw [either] at x
  rw [two] at z
  exact ⟨_,Assemble.high disj x room z⟩

end Language
end
end LocalClasses
open LocalClasses
#print axioms unionGraph
#print axioms Language.reverseAt
