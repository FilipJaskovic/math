import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.ProductTests

/-! A countable list of product requirements. Its entries are
predicates on the old order. Reading the guards only requires
these entries for branches of original names. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]
namespace Grid
variable {Z : Grid D I κ P K} {d : Cone D} {F : I → κ → Bool}

variable (Z : Grid D I κ P K) (U : Schedule P (· ≤ ·))

variable (T : Shelf (Node D I κ))

def records {L : Type 1} [Order L] (L₀ : Schedule L (· ≤ ·)) (A : L → Prop) :=
  L₀.tested (Basis.testAt A)

structure Original : Prop where
  live : U.tested (fun _ => True)
  guards : ∀ {ι : Type 1} {s : ι → Option (Node D I κ)} {x : ι → Name (Node D I κ)},
    T.old (Tree.node ι s x) → ∀ i c, s i = some c →
      Z.oldGuard c ∧ records U (fun p => Z.basis.above p c)
  members : ∀ {u v}, T.old u → T.old v → ∀ A, Z.basis.memProbes u v A → records U A
  equal : ∀ {u v}, T.old u → T.old v → ∀ A, Z.basis.eqProbes u v A → records U A
  ask : ∀ {n : Nat} (f : T.Ask n) (v : Fin n → T.Old), records U (f.force Z.basis v)

variable {Z U T}

theorem guard {c : Node D I κ} (i : initial d) (k : Z.oldGuard c)
    (l : Basis.tests (Z.cone F d) (fun p => Z.basis.above p c)) :
    on F d c ↔ Z.basis.readGuard (Z.cone F d) (some c) := by
  constructor
  · intro b
    obtain ⟨p,v,u|w⟩ := l
    · exact ⟨p,v,u⟩
    obtain ⟨r,t,y⟩ := joint k b v
    exact (w r t y).elim
  rintro ⟨p,v,t⟩
  change c ≤ Z.mark p at t
  exact ⟨fun i j b w => v.1 i j b (t.bits i j b w),i t.dia v.2⟩

theorem observe (a : Original Z U T) (i : initial d) (g : U.met (Z.cone F d).seen) :
    T.Observed Z.basis Z.mark (Z.cone F d) (on F d) ∧ Shelf.Ask.decided T Z.basis (Z.cone F d) := by
  obtain ⟨p,v,_⟩ := g _ a.live
  refine ⟨⟨fun _ => Iff.rfl,⟨p,v⟩,?_,
    fun h k _ u => g _ (a.members h k _ u),fun h k _ u => g _ (a.equal h k _ u)⟩,
    fun f w => g _ (a.ask f w)⟩
  intro ι s x h j
  cases y : s j with
  | none => exact ⟨fun _ => ⟨p,v,trivial⟩,fun _ => trivial⟩
  | some c =>
    have l := a.guards h j c y
    exact guard i l.1 (g _ l.2)
end Grid
end
end CountableGround

#print axioms CountableGround.Grid.observe
