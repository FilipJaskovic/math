import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.UntypedValues

/-! For each supported graph name there is a dense test ruling
out an injection into any tagged multiple of the parents. The test
and the atomic truth requirements are ground sets. The same argument
applies to ordinal codes for the parents and for individual fibres. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
namespace Uncovered
variable {K L : Type 1} (u : S.Point κ) (dest : K → (L → labels N) → labels N → S.Point κ)
  {F : labels N → κ → Bool} {d : Cone S.conditions}

variable (A : Dictionary) (tag : K → Pure)

def collisionFree (v : Pure) :=
  ∀ x y z, Member (pair PUnit.unit x z) v → Member (pair PUnit.unit y z) v → x ≈ₜ y

def assigned (v : Pure) (tag : K → Pure) (x : Pure) :=
  ∃ k, Member (pair PUnit.unit x (tag k)) v

def intoParents (v : Pure) (A : Dictionary) (F : labels N → κ → Bool) (tag : K → Pure) :=
  ∀ i : labels N, i.1 = false → ∃ k j, j.1 = true ∧
    Member (pair PUnit.unit (point A F i) (pair PUnit.unit (tag k) (point A F j))) v

def check (F : labels N → κ → Bool) (d : Cone S.conditions)
    (P : Marked S.ground κ → Prop) :=
  ∃ m, (marked F d).seen m ∧ P m

theorem gap_dense (h : symmetric M (N:=N) u) (p : Marked S.ground κ) :
    DenseHere p (decisions u (arrow S κ A tag)).gapTest :=
  (decisions u _).gap_dense (supported u _ h (arrow_move A tag))
    (Size.nat.via (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)) p

variable (r : (atoms S.ground κ).realized (marked F d) (on F d)) (t : ∃ p, d.seen p)
  (fi : Function.Injective F)
include r t fi

theorem gap (g : met u (arrow S κ A tag) F d)
    (test : check F d (decisions u (arrow S κ A tag)).gapTest) :
    ¬(collisionFree (val (on F d) u) ∧ intoParents (val (on F d) u) A F tag) := by
  rintro ⟨k,f⟩
  apply (decisions u (arrow S κ A tag)).obstruction
    (d:=marked F d) (fun _ i => i.1 = false) (fun x => ∀ l, (x l).1 = true) test
  constructor
  · intro n x i j l v
    exact point_inj A fi (k _ _ _ ((read_arrow u A tag r t g n x i).mp l)
      ((read_arrow u A tag r t g n x j).mp v))
  intro _ _ i e
  obtain ⟨n,j,l,k⟩ := f i e
  exact ⟨n,fun _ => j,fun _ => l,(read_arrow u A tag r t g n _ i).mpr k⟩

theorem noCoding (want : Marked S.ground κ → labels N → Prop)
    (g : met u (numbered S κ A tag) F d)
    (test : check F d ((decisions u (numbered S κ A tag)).fails want (fun _ => True)))
    (k : collisionFree (val (on F d) u)) :
    ¬ ∀ m, (marked F d).seen m → ∀ i, want m i → assigned (val (on F d) u) tag (point A F i) := by
  intro h
  apply (decisions u (numbered S κ A tag)).obstruction (d:=marked F d) want (fun _ => True) test
  constructor
  · intro n x i j l v
    exact point_inj A fi (k _ _ _ ((read_numbered u A tag r t g n x i).mp l)
      ((read_numbered u A tag r t g n x j).mp v))
  intro m l i e
  obtain ⟨n,w⟩ := h m l i e
  exact ⟨n,PEmpty.elim,trivial,(read_numbered u A tag r t g n _ i).mpr w⟩

theorem parents (g : met u (numbered S κ A tag) F d)
    (test : check F d (decisions u (numbered S κ A tag)).parentTest)
    (k : collisionFree (val (on F d) u)) :
    ¬ ∀ i : labels N, i.1 = true → assigned (val (on F d) u) tag (point A F i) :=
  fun h => noCoding u A tag r t fi (fun _ i => i.1 = true) g test k (fun _ _ => h)

theorem fibre (j : labels N) (g : met u (numbered S κ A tag) F d)
    (test : check F d ((decisions u (numbered S κ A tag)).fibreTest j))
    (k : collisionFree (val (on F d) u)) :
    ¬ ∀ i, (∃ s, d.seen s ∧ s.Edge i j) → assigned (val (on F d) u) tag (point A F i) :=
  fun h => noCoding u A tag r t fi (fun m i => m.dia.Edge i j) g test k
    (fun m a i v => h i ⟨m.dia,a.2,v⟩)

end Uncovered
end Setup
end
end DiagramStage.Construction

open DiagramStage.Construction.Setup.Uncovered
#print axioms gap
#print axioms parents
#print axioms fibre
