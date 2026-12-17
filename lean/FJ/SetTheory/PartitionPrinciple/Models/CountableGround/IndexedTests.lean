import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.IndexedClosure

/-! The schedule of marks can be specified on the original
indices and their formula tests, even if other presentations
of the same names occur as operands of later operations. -/
namespace CountableGround
open DiagramForcing LocalClasses
open LiftedProbe (Order)
open HorizontalSuffix (Thin)
noncomputable section
variable {D I κ P K : Type 1}

open ProductName SymmetricTree
variable [Order D] [Order P]

open DiagramStage.Construction.Setup Material.Evidence
open Tree Name
namespace Grid
variable {N : Type 1} (Z : Grid D (labels N) κ P K) (U : Schedule P (· ≤ ·))
    (A : Dictionary) (B : Roster D N)
    {F : labels N → κ → Bool} {d : Cone D}

open Ground (Above FibreInventory)
variable (L₀ : Schedule D (· ≤ ·))
variable {q t : D} {W J J' : Type 1}

variable {X : Type 1} (C : Catalogue (Node D (labels N) κ) X)

structure Indexed : Prop where
  live : U.tested (fun _ => True)
  guards : ∀ i j c, C.guard i j = some c →
    Z.oldGuard c ∧ records U (fun p => Z.basis.above p c)
  members : ∀ a b Q, Z.basis.memProbes (C.tree a) (C.tree b) Q → records U Q
  equal : ∀ a b Q, Z.basis.eqProbes (C.tree a) (C.tree b) Q → records U Q
  ask : ∀ {n : Nat} (f : Catalogue.Test X n) (v : Fin n → X), records U (C.check Z.basis f v)

def experiments :=
  ∀ a, ∃ (W : Type 1) (H : Triples N W), U.tested (fails H (verdict Z A (C.tree a) H))

def queries (E : Type 1) :=
  ∀ a, ∃ (Q : Type 1) (Y : Demand N E P Q),
    U.tested Y.prepare ∧ (∀ q k, records U (Y.hit q k)) ∧
    (∀ k i p, (Y.rule k i).holds p ↔ i.1 = false ∧
      (Z.basis.mem (Tree.pair none (letter A i) (constant ((A E).code k)))
        (C.tree a)).holds p) ∧
    (∀ q, oldOrder A C.lists (Subtype (Y.site q)) ∧ C.lists (Y.list A q))

variable {Z U C L₀ A B}

theorem Indexed.original (h : Indexed Z U C) : Original Z U C.shelf := by
  refine ⟨h.live,?_,?_,?_,?_⟩
  · rintro ι s x ⟨a,v⟩ i c r
    obtain ⟨j,e,_⟩ := (matching.mp (C.split v)).1 i
    exact h.guards a j c (e.symm.trans r)
  · rintro x y ⟨a,l⟩ ⟨b,r⟩ Q w
    exact h.members a b _ (Z.basis.memChecks l r w)
  · rintro x y ⟨a,l⟩ ⟨b,r⟩ Q w
    exact h.equal a b _ (Z.basis.eqChecks l r w)
  intro n f v
  rw [Catalogue.codeTest Z.basis f (Catalogue.represents v)]
  exact h.ask _ _

theorem conflict (h : experiments Z U A C) : conflictsListed Z U C.shelf A := by
  rintro x ⟨a,v⟩
  obtain ⟨W,H,k⟩ := h a
  have w : verdict Z A x H = verdict Z A (C.tree a) H :=
    funext fun _ => funext fun _ => Z.basis.memSame (Eqv.refl _) v
  exact ⟨W,H,w.symm ▸ k⟩

theorem queryTests {E : Type 1} (h : queries Z U A C E) : requested Z U C.shelf A E := by
  rintro x ⟨a,v⟩
  obtain ⟨Q,Y,b,c,e,k⟩ := h a
  refine ⟨Q,Y,b,c,?_,k⟩
  intro j i p
  rw [Z.basis.memSame (Eqv.refl _) v]
  exact e _ _ _
end Grid
end
end CountableGround

#print axioms CountableGround.Grid.Indexed.original
