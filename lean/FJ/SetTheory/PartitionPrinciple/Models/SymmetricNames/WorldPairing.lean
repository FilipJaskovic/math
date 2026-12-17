import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldReading

/-! Join two name lists. This operation suffices for a common
upper bound under inclusion, the only union operation used by
the material comparison. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

variable {ι α : Type 1} {s : ι → Option C} {x : ι → Name C}
    {t : α → Option C} {y : α → Name C}

def join (s : ι → Option C) (x : ι → Name C) (t : α → Option C) (y : α → Name C) :=
  node (Sum ι α) (Sum.elim s t) (Sum.elim x y)

def Merges (S : Shelf C) :=
  ∀ {ι α : Type 1} {s : ι → Option C} {x : ι → Name C}
    {t : α → Option C} {y : α → Name C},
    S.old (node ι s x) → S.old (node α t y) → S.old (join s x t y)

@[instance_reducible] def pairing (S : Shelf C) (on : C → Prop) (h : S.Merges) : Material.Pairing (S.World on) where
  two := two
  mem := hasTwo _ _ _
  eq _ _ := rfl
  merge := by
    intro a b
    induction a using byName with | m u k =>
    induction b using byName with | m v l =>
    cases u with | node ι s x =>
    cases v with | node α t y =>
    refine ⟨obj on (h k l),?_,?_⟩
    · intro z
      induction z using byName with | m w p =>
      rw [member,member]
      rintro ⟨⟨i,r⟩,q⟩
      exact ⟨⟨.inl i,r⟩,q⟩
    intro z
    induction z using byName with | m w p =>
    rw [member,member]
    rintro ⟨⟨j,r⟩,q⟩
    exact ⟨⟨.inr j,r⟩,q⟩

variable {G : Type 1} [DiagramSelection.Group G] [DiagramSelection.Action G C] {g : G}

theorem join_moves (h : move g (node ι s x) ≈ₜ node ι s x)
    (k : move g (node α t y) ≈ₜ node α t y) :
    move g (join s x t y) ≈ₜ join s x t y := by
  apply matching.mpr
  constructor
  · rintro (i|j)
    · obtain ⟨m,u⟩ := (matching.mp h).1 i
      exact ⟨.inl m,u⟩
    obtain ⟨m,u⟩ := (matching.mp k).1 j
    exact ⟨.inr m,u⟩
  rintro (i|j)
  · obtain ⟨m,u⟩ := (matching.mp h).2 i
    exact ⟨.inl m,u⟩
  obtain ⟨m,u⟩ := (matching.mp k).2 j
  exact ⟨.inr m,u⟩

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.pairing
