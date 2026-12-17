import FJ.SetTheory.PartitionPrinciple.Logic.Forcing.Interpretation
import FJ.SetTheory.PartitionPrinciple.Logic.Extension
import FJ.SetTheory.PartitionPrinciple.Logic.Products
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Statements

/-! Enumerate one model and read the assertions in the pure membership language. -/
namespace ChoiceProofs.Logic.Paper
open Material.Cardinals
open CountableGround

/-- Change just the last assertion when the width is prescribed. -/
def withConclusions (r : Sentence) (s : Sentence) :=
  separated s ∨ s = products.neg ∨ s = choiceOnRows ∨ s = equalOnRows ∨ s = r

theorem readModel {s : Sentence} {V : Type 2} [Material.Language V] [Material.Sets V]
    [Material.Pairing V] [Base V] {B H : V} (b : Closure.Bound Nat V)
    (w : WellFounded (fun x y : V => x ∈ y)) (f : Material.ZF V)
    (t : Material.PP V) (n : ¬Material.FB V) (c : Material.ChoiceWO V)
    (m : MemberChoice V) (p : Material.BadPartition B H) (a : ∀ w : Fin 0 → V, Sat s w) :
    ∃ d : Listing V, WellFounded d.rel ∧ ACWO d.rel ∧ models d.rel (withConclusions s) := by
  obtain ⟨d⟩ := Listing.existsListing f b
  refine ⟨d,d.wf w,d.choiceWO f c,?_⟩
  rintro q' (((u|rfl)|rfl)|rfl|rfl|rfl|rfl)
  · exact zf_truth.mpr (d.zf f) q' u
  · exact pp_truth.mpr (d.pp t)
  · exact fun q => d.failure n (fb_truth.mp q)
  · exact fun q => d.noProducts p (product_truth.mp q)
  · exact (d.truth _ Fin.elim0).mpr (sat_choiceOnRows m _)
  · exact (d.truth _ Fin.elim0).mpr (sat_equalOnRows m _)
  exact (d.truth _ Fin.elim0).mpr (a _)

end ChoiceProofs.Logic.Paper
