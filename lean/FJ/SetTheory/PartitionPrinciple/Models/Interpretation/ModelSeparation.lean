import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelConclusion
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelDescent

/-! Passing the witness through a transitive inclusion. For the
negative test the proposed graph ranges only over sets from the
smaller model. No power set is assumed to be preserved. -/
namespace Material
universe u v
variable {V : Type u} {U : Type v} [Language V] [Language U]
open Language Sets

namespace Inside
variable [Sets V] [Sets U] (n : Inside V U)
variable {a b r x y z : V} {i j : U}

variable {B H w : V}

section
omit [Sets U]

theorem fibre (r i : V) :
    n.same (fun z => edge r z i) (fun z => edge (n.up r) z (n.up i)) := by
  intro u
  constructor
  · intro h
    obtain ⟨_,_,rfl,t,v⟩ := n.endpoints h
    cases n.inj t
    exact ⟨_,v,rfl⟩
  rintro ⟨_,m,rfl⟩
  exact n.edgeEq.mpr m

omit [Sets V] in
theorem tags (H r : V) : n.same (tagged H r) (tagged (n.up H) (n.up r)) := by
  intro u
  constructor
  · rintro ⟨i,z,m,h,rfl⟩
    obtain ⟨_,_,rfl,rfl,v⟩ := n.endpoints h
    exact ⟨_,⟨_,_,n.mem.mp m,v,rfl⟩,(n.pairs ..).symm⟩
  rintro ⟨_,⟨_,_,m,h,rfl⟩,rfl⟩
  exact ⟨_,_,n.mem.mpr m,n.edgeEq.mpr h,n.pairs ..⟩

def summands (H r : V) := ∀ i, i ∈ n.up H →
  ∃ f g, Injection (el (n.up H)) (fun z => edge (n.up r) z i) (n.up f) ∧
         Injection (fun z => edge (n.up r) z i) (el (n.up H)) (n.up g)

theorem fibreTest (k : n.summands H r) : FibreTest H r := by
  intro i m
  obtain ⟨f,g,b,a⟩ := k _ (n.mem.mpr m)
  exact ⟨_,_,(n.injEq (n.elements H) (n.fibre r i)).mp b,
    (n.injEq (n.fibre r i) (n.elements H)).mp a⟩

end

def obstruction (H r : V) := ∀ j, ¬Injection (tagged (n.up H) (n.up r))
    (el (prod (n.up H) (n.up H))) (n.up j)

theorem gap (k : n.obstruction H r) : Gap H r :=
  fun j e => k j ((n.injEq (n.tags H r) (n.productSame H H)).mpr e)

theorem separation (em : Bivalent V)
    (h : sub (n.up H) (n.up w)) (b : sub (n.up B) (n.up w))
    (disj : ∀ x, x ∈ n.up H → x ∉ n.up B)
    (s : n.covers B) (q : n.comparisons B H)
    (m : Maps (el (n.up B)) (el (n.up H)) (n.up r))
    (f : n.summands H r) (g : n.obstruction H r) : PP V ∧ ¬FB V :=
  Material.separation em (n.subset.mp h) (n.subset.mp b)
    (fun _ v t => disj _ (n.mem.mpr v) (n.mem.mpr t)) (n.seed s) (n.alternatives q)
    ((n.mapEq (n.elements B) (n.elements H)).mp m) (n.fibreTest f) (n.gap g)

end Inside
end Material
#print axioms Material.Inside.separation
