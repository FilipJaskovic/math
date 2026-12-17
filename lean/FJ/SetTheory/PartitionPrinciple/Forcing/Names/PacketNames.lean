import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.PowerValues
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.GraphNamesHS

/-! Input names for a labelled power and for two tagged copies of
one set. A packet only needs a single placement covering its entries.
For ordered pairs the two supports also work separately. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace ProductName
open Ground
variable {H W : Type 1} [Group H] [Action H I] [Action H (Above q)]
  {B : Basis H I κ} {u : Form}

variable {K E : Type 1}

abbrev Many (K E κ : Type 1) := Form.packet K E (L κ)
def many (x : Packet K E I) : (Many K E κ).Raw (Node D I κ) :=
  ⟨x.tag,fun j => label (x.data j)⟩

def together (J : Ground D I G) (K E : Type 1) :=
  ∀ x : Packet K E I, ∃ p, ∀ n, J.has p (x.data n)

theorem many_name (all : together J K E) (w : Packet K E I) :
    (Many K E κ).HS (G:=G) J.Fix (many (D:=D) w) := by
  obtain ⟨p,h⟩ := all w
  refine ⟨⟨p,?_⟩,fun i => label_HS ⟨p,h i⟩⟩
  intro g e
  exact Packet.ext rfl (fun i => label_fixed (h i) g e)

variable (k : Fixing J q H)

theorem many_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (all : together J K E)
    (T : Clauses B.Below (Above q) (Packet K E I) I) :
    (Gph (Many K E κ) κ).HS (G:=G) J.Fix (graph many (Fixing.translateLabels H T)) := by
  apply labels_HS k covers fixers (many_name all) _ T
  intro a w
  refine Packet.ext rfl ?_
  intro j
  change label (κ:=κ) (D:=D) (a • w.data j) = (L κ).shift (k.perm a) (label (w.data j))
  rw [label_shift,k.index]

theorem doubled_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (T : Clauses B.Below (Above q) (Packet DiagramForcing.Two PUnit.{2} I) I) :
    (Gph (Many DiagramForcing.Two PUnit.{2} κ) κ).HS (G:=G) J.Fix (graph many (Fixing.translateLabels H T)) := by
  refine many_HS k covers fixers ?_ T
  intro w
  obtain ⟨p,h⟩ := covers (w.data PUnit.unit)
  exact ⟨p,by rintro ⟨⟩; exact h⟩

def decoded (F : I → κ → Bool) (w : Packet K E I) : Packet K E (κ → Prop) :=
  ⟨w.tag,fun i => reads F (w.data i)⟩

omit [Action H (Above q)] in
theorem many_value (T : Clauses B.Below (Above q) (Packet K E I) I) (t : ∃ r, d.seen r) :
    relation F d (graph many T) =
    T.denotation (active B F) (d.above q) (decoded F) (reads F) :=
  graph_value many T t (fun _ => Packet.ext rfl (fun _ => label_eval t _))

abbrev Two (κ : Type 1) := Form.pair (L κ) (L κ)
def two (x : Visible.Pair I) : (Two κ).Raw (Node D I κ) :=
  (label (x.data .lo),label (x.data .hi))

theorem pair_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (T : Clauses B.Below (Above q) (Visible.Pair I) I) :
    (Gph (Two κ) κ).HS (G:=G) J.Fix (graph two (Fixing.translateLabels H T)) := by
  refine labels_HS (name:=two) k covers fixers (fun w =>
    ⟨label_HS (covers (w.data .lo)),label_HS (covers (w.data .hi))⟩) ?_ T
  intro a w
  have e (j : DiagramForcing.Two) : label (D:=D) (κ:=κ) (a • w.data j) =
      (L κ).shift (k.perm a) (label (w.data j)) := by rw [label_shift,k.index]
  exact Prod.ext (e .lo) (e .hi)

omit [Action H (Above q)] in
theorem pair_value (T : Clauses B.Below (Above q) (Visible.Pair I) I) (t : ∃ r, d.seen r) :
    relation F d (graph two T) =
    T.denotation (active B F) (d.above q) (Visible.pair (reads F)) (reads F) :=
  graph_value two T t (fun w => Prod.ext (label_eval t (w.data .lo)) (label_eval t (w.data .hi)))
end ProductName
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.many_HS
#print axioms DiagramForcing.ProductName.many_value
#print axioms DiagramForcing.ProductName.pair_HS
#print axioms DiagramForcing.ProductName.pair_value
