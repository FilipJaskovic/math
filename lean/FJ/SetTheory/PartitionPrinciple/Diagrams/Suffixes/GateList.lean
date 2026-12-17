import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Filtration
import FJ.SetTheory.PartitionPrinciple.Diagrams.Alignments

/-! One countable list for all alignments of a fixed sequence.
The gate can be taken to be the original sequence entry itself. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

variable {I : Type 1} [Order I]


structure GateList (n : Nat → T) where
  list : Nat → T
  earlier : T → T → Prop
  wf : WellFounded earlier
  drop : ∀ x N, x ≤ n N → (∃ i, x = list i) ∨
    ∀ l k d, n l*d = n k → n N ≤ x*d → earlier (x*d) x

namespace Operations
variable (O : Operations I T)

def seeds (n : Nat → T) (x : T) := (∃ i, x = n i) ∨ ∃ l k, n l*x = n k

theorem countSeeds (n : Nat → T) : Thin (seeds n) := by
  apply Thin.union
  · exact Thin.seq (fun i => Thin.single (n i))
  apply Thin.seq
  intro l
  apply Thin.seq
  intro k
  by_cases p : ∃ x, n l*x = n k
  · obtain ⟨x,h⟩ := p
    exact (Thin.single x).shrink (fun _ e => cancel (e.trans h.symm))
  exact ⟨fun _ => none,fun x h => (p ⟨x,h⟩).elim⟩

theorem lists (h : O.Sound) (n : Nat → T) : Nonempty (GateList n) := by
  obtain ⟨J,t,a,c⟩ := O.covering h (countSeeds n)
  obtain ⟨l,b⟩ := (O.thin t).total (x:=1)
  refine ⟨⟨l,O.earlier J,O.earlierWF J,?_⟩⟩
  intro x N p
  by_cases r : (O.group J).mem x
  · exact Or.inl (b x r)
  exact Or.inr (fun i j d k q => O.drop h c r (a _ (Or.inl ⟨N,rfl⟩))
    (a _ (Or.inr ⟨i,j,k⟩)) p q)

theorem control (h : O.Sound) (n : Nat → T) :
    ∃ l : Nat → T, ∀ A : Nat → T → Prop, (∃ i x, A i x) →
    (∀ i x, A i x → ∃ j, x ≤ n j) →
    (∀ i x, A i x → ∀ N, ∃ k d, i ≤ k ∧ n i*d = n k ∧ A k (x*d) ∧ n N ≤ x*d) →
    ∃ i j, A i (l j) := by
  obtain ⟨g⟩ := O.lists h n
  refine ⟨g.list,?_⟩
  rintro A ⟨i,x,s⟩ a b
  induction x using g.wf.induction generalizing i with
  | h x ih =>
    obtain ⟨j,u⟩ := a i x s
    rcases g.drop _ j u with ⟨k,rfl⟩ | t
    · exact ⟨_,_,s⟩
    obtain ⟨k,d,_,e,m,q⟩ := b i x s j
    exact ih _ (t _ _ _ e q) _ m

end Operations

namespace Stage
open DiagramStage
variable {P : Type 1} [Joins T] [Order P] [Mul P] [System P T]

instance ground (T : Type 1) [Monoid T] [Joins T] : Horizontal T where
  old _ := True
  right := leIff.mp
  mulExt := append
  prefLe := cancelLe
  join := Joins.inter
  oldJoin := by intros; trivial

instance arrows (P : Type 1) {T : Type 1} [Monoid T] [Joins T] [Order P] [Mul P]
    [System P T] : Data P T where
  hor := System.endpt
  act := System.root
  size _ := 0
  letter _ := False

instance cones : DiagramAlignments.Cones P T where
  horiz := System.hor
  active := System.active
  vertical := System.vertical
  factor := System.divide
  actProduct := System.mulRoot
  horProduct := System.mulEnd
  sameLeft := System.sameLeft
  intersection := System.joins

open DiagramAlignments
variable {I' G : Type 1} {U : Ideal P} (f : DiagramAlignments.Path U)
  (r : Placement P T I') (O : Operations I T)

def base (h : O.Sound) : Base f :=
  let g := Classical.choice (O.lists h (fun i => System.endpt (f.atStep i)))
  { list := g.list
    earlier := g.earlier
    wf := g.wf
    gate := by
      intro x N p
      rcases g.drop _ _ p with c|d
      · exact Or.inl c
      exact Or.inr ⟨_,Order.rfl,fun l k _ => d l k⟩ }

theorem codes (h : O.Sound) (apply : G → I' → I')
    (c : ∀ g, Align f r (apply g)) :
    ∃ code : G → Nat × Nat, ∀ g k, code g = code k →
      ∃ n, ∀ i, r.inDiagram (f.atStep n) i → apply g i = apply k i :=
  countableCodes (base f O h) apply c

end Stage
end
end HorizontalSuffix
#print axioms HorizontalSuffix.Operations.control
#print axioms HorizontalSuffix.Stage.codes
