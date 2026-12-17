import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.CountableTests

/-! External filter construction separately for the original
binary indices and the original diagram order. A union of
countably many binary conditions can be new. It is only used
to describe an array in the surrounding universe. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

def grows (b : K → Bits I κ) (p q : K) := (b p).Extends (b q)
def compatible (b : K → Bits I κ) (F : I → κ → Bool) (p : K) := (b p).Read F

theorem array {b : K → Bits I κ} (k : K) (T : Tests K (grows b)) :
    ∃ F, T.met (compatible b F) := by
  classical
  obtain ⟨v,e,h⟩ := T.list (fun _ => Bits.Extends.self _) k
  obtain ⟨c,l⟩ := Bits.countablyClosed (fun n => b (v n)) e
  let F (i : I) (j : κ) := if c.bit i j true then true else false
  have r : c.Read F := by
    intro i j w a
    unfold F
    split
    · rename_i t
      exact c.clear t a
    rename_i t
    cases w
    · rfl
    exact (t a).elim
  refine ⟨F,?_⟩
  intro A u
  obtain ⟨_,⟨n,rfl⟩,g⟩ := h A u
  exact ⟨_,fun i j w t => r i j w (l n i j w t),g⟩

variable [Order D]

def initial (d : Cone D) := ∀ ⦃p q⦄, p ≤ q → d.seen q → d.seen p

theorem diagram (p : D) (T : Tests D (· ≤ ·)) :
    ∃ d : Cone D, (∃ q, d.seen q) ∧ initial d ∧ T.met d.seen := by
  obtain ⟨v,u,a⟩ := T.list (fun _ => Order.rfl) p
  have monotone (m n : Nat) (k : m ≤ n) : v m ≤ v n := by
    induction k with
    | refl => exact Order.rfl
    | @step t _ h => exact Order.trans h (u t)
  let d : Cone D :=
    { seen := fun q => ∃ n, q ≤ v n
      common := by
        rintro x y ⟨m,i⟩ ⟨n,j⟩
        exact ⟨v (max m n),⟨_,Order.rfl⟩,
          Order.trans i (monotone _ _ (Nat.le_max_left m n)),
          Order.trans j (monotone _ _ (Nat.le_max_right m n))⟩ }
  refine ⟨d,⟨v 0,0,Order.rfl⟩,?_,?_⟩
  · rintro _ _ k ⟨n,w⟩
    exact ⟨n,Order.trans k w⟩
  intro A t
  obtain ⟨_,⟨n,rfl⟩,g⟩ := a A t
  exact ⟨v n,⟨n,Order.rfl⟩,g⟩
end
end CountableGround

#print axioms CountableGround.array
#print axioms CountableGround.diagram
