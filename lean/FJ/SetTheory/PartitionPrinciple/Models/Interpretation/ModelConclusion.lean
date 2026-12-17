import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSums
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelFive

/-! The final implications in the language of sets. The tests on
the five graphs, the parent relation, the partial covers, and the
wellordered lists are hypotheses about the same structure V. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def FibreTest (H r : V) := ∀ i, i ∈ H →
  ∃ f g, Injection (el H) (fun z => edge r z i) f ∧
         Injection (fun z => edge r z i) (el H) g

def Gap (H r : V) := ∀ j, ¬Injection (tagged H r) (el (prod H H)) j

variable {B H r w : V}

theorem failure (em : Bivalent V) (m : Maps (el B) (el H) r)
    (a : FibreTest H r) (g : Gap H r) : ¬FB V := by
  intro fb
  obtain ⟨f,v,k⟩ := family m
  obtain ⟨c,u,h⟩ := constant H
  obtain ⟨X,l,t⟩ := total m v k
  have same : ∀ i x y, edge f i x → edge c i y → bijects x y := by
    intro i x y e e'
    obtain ⟨p,s⟩ := (k ..).mp e
    obtain ⟨_,_,b,d⟩ := a _ p
    have eq : el x = fun z => edge r z i := funext (fun z => propext (s z))
    cases ((h ..).mp e').2
    rw [← eq] at b d
    exact Bernstein.bijection em d b
  obtain ⟨j,_,i,_⟩ := fb _ _ _ _ _ v u same l (square h)
  rw [t] at i
  exact g j i

theorem separation (em : Bivalent V)
    (h : sub H w) (b : sub B w) (disj : ∀ x, x ∈ H → x ∉ B)
    (s : Seed B) (a : Alternatives B H)
    (m : Maps (el B) (el H) r) (f : FibreTest H r) (g : Gap H r) :
    PP V ∧ ¬FB V :=
  ⟨pp s (a.localCodes h b disj),failure em m f g⟩

end Material
#print axioms Material.failure
#print axioms Material.separation
