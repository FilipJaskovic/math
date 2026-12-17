import FJ.SetTheory.PartitionPrinciple.Cardinals.Transport
import FJ.SetTheory.PartitionPrinciple.Cardinals.ProductFunctions

/-! If the full power set has size T × B for a wellordered factor T,
the same factor can be used in the base and in every fibre.
The construction never needs a simultaneous family of fibre bijections. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {B H Y T r j : V}

theorem timesSquare (p : T ⊗ T ≈ₛ T) (q : H ⊗ H ≈ₛ H) :
    (T ⊗ H) ⊗ (T ⊗ H) ≈ₛ T ⊗ H :=
  (assoc ..).trans (((Same.refl _).prod (cross ..)).trans
    ((assoc ..).symm.trans (p.prod q)))

namespace Amplify

def send (r j z : V) := ev j (pair (left z) (ev r (right (right z))))

omit [Sets V] in
theorem defined (r j : V) : Fn (send r j) :=
  fun z => fnEv j (z.left.pair (fnEv r z.right.right))

theorem lands (f : Projects B H r) (k : Injection (el (T ⊗ H)) (el Y) j)
    {z} (b : z ∈ T ⊗ T ⊗ B) : send r j z ∈ Y := by
  obtain ⟨a,y,u,v,rfl⟩ := prod_mem.mp b
  obtain ⟨x,c,_,w,rfl⟩ := prod_mem.mp v
  simp only [send,left_pair,right_pair]
  exact at_val k.toMaps (product.mpr ⟨u,at_val f.1 w⟩)

theorem fibre (f : Projects B H r) (k : Injection (el (T ⊗ H)) (el Y) j)
    (m : T ⊗ H ≈ₛ Y) {i x} (u : i ∈ T) (v : x ∈ H) :
    row (T ⊗ T ⊗ B) (send r j) (ev j (pair i x)) ≈ₛ Y := by
  refine Same.trans (B:=T ⊗ row B (ev r) x) ?_ (((Same.refl _).prod (f.2.2 x v)).trans m)
  have shape {z} (a : z ∈ row (T ⊗ T ⊗ B) (send r j) (ev j (pair i x))) :
      ∃ y, y ∈ T ⊗ row B (ev r) x ∧ z = pair i y := by
    obtain ⟨b,d⟩ := (mem_row (defined r j)).mp a
    obtain ⟨l,y,t,h,rfl⟩ := prod_mem.mp b
    obtain ⟨b,c,e,o,rfl⟩ := prod_mem.mp h
    simp only [send,left_pair,right_pair] at d
    have z := cancel k (product.mpr ⟨t,at_val f.1 o⟩) (product.mpr ⟨u,v⟩) d
    obtain ⟨rfl,rfl⟩ := pair_eq z
    exact ⟨_,product.mpr ⟨e,(mem_row (fnEv r)).mpr ⟨o,rfl⟩⟩,rfl⟩
  constructor
  · refine embed (f:=right) (fun z => z.right) ?_ ?_
    · intro z b
      obtain ⟨y,d,rfl⟩ := shape b
      rwa [right_pair]
    intro x y b c g
    obtain ⟨_,_,rfl⟩ := shape b
    obtain ⟨_,_,rfl⟩ := shape c
    simp only [right_pair] at g
    rw [g]
  refine embed (f:=pair i) (fun z => (Expr.const i).pair z) ?_ (fun _ _ p => (pair_eq p).2)
  intro z b
  obtain ⟨a,c,d,w,rfl⟩ := prod_mem.mp b
  obtain ⟨s,g⟩ := (mem_row (fnEv r)).mp w
  exact (mem_row (defined r j)).mpr ⟨product.mpr ⟨u,product.mpr ⟨d,s⟩⟩,
    by simp only [send,right_pair,left_pair,g]⟩


theorem gap (t : Basis B H) (o : WO T) (u : Inh T) (m : T ⊗ H ≈ₛ Y)
    {I} (w : WO I) : ¬T ⊗ B ≼ I ⊗ Y := by
  obtain ⟨a,d⟩ := u
  intro v
  exact t.gap (w.prod o) ((coord₂ d).trans (v.trans ((prodLe (le_refl _) m.bwd).trans
    (assoc ..).bwd)))

theorem partition (t : Basis B H) (o : WO T) (u : Inh T) (d : T ⊗ T ≈ₛ T)
    (m : T ⊗ H ≈ₛ Y) : BadPartition (T ⊗ T ⊗ B) Y := by
  have sq := (m.symm.prod m.symm).trans ((timesSquare d t.hh).trans m)
  obtain ⟨z,c⟩ := u
  obtain ⟨r,f⟩ := BadProjection t.partition
  obtain ⟨j,_,k,l⟩ := m.bij
  have tag {y} (v : y ∈ Y) : ∃ i x, i ∈ T ∧ x ∈ H ∧ y = ev j (pair i x) := by
    obtain ⟨a,b⟩ := l _ v
    obtain ⟨i,x,h,w,rfl⟩ := prod_mem.mp (k.src b)
    exact ⟨i,x,h,w,(value k.unique b).symm⟩
  obtain ⟨q,a,b,s⟩ := into (defined r j) (fun h => lands f k h)
  refine ⟨sq.bij,⟨q,a,b,?_,?_⟩,?_⟩
  · intro y v
    obtain ⟨i,x,w,h,rfl⟩ := tag v
    obtain ⟨p,g⟩ := f.2.1 _ h
    exact ⟨pair i (pair z p),(s ..).mpr ⟨product.mpr ⟨w,product.mpr ⟨c,f.1.src g⟩⟩,
      by simp only [send,left_pair,right_pair,value f.1.unique g]⟩⟩
  · intro y v
    obtain ⟨i,x,w,h,rfl⟩ := tag v
    refine ⟨_,?_,(fibre f k m w h).bij⟩
    intro a
    rw [mem_row (defined r j),s,eq_comm (a:=ev j _)]
  intro v
  exact gap t o ⟨z,c⟩ m wo_one ((coord₂ c).trans
    (v.trans (sq.fwd.trans (one_prod Y).bwd)))

end Amplify


/-- Theorem A needs the wellordered factor to absorb its countable
power. It need not inject into the parent set. -/
structure PartitionOnPower (K Y o : V) : Prop where
  subset : sub Y (power K)
  countable : functions o Y ≈ₛ Y
  partition : BadPartition (power K) Y
  gap : ∀ I, WO I → ¬power K ≼ I ⊗ Y

theorem amplify {K o : V} (t : Basis B H) (u : Omega o)
    (j : power K ≈ₛ T ⊗ B) (v : WO T) (s : T ⊗ T ≼ T) (i : Inh T)
    (f : functions o T ≈ₛ T) (g : functions o H ≈ₛ H) :
    ∃ Y, PartitionOnPower K Y o := by
  obtain ⟨Y,k,m⟩ := asSubset ((prodLe (le_refl T) t.hb).trans j.bwd)
  obtain ⟨_,p⟩ := i
  have d : T ⊗ T ≈ₛ T := ⟨s,coord₂ p⟩
  have w : power K ≈ₛ T ⊗ T ⊗ B := j.trans ((d.symm.prod (.refl _)).trans (assoc ..))
  exact ⟨Y,k,((Same.refl o).functions m.symm).trans ((stableProduct u.inh f g).trans m),
    movePartition (Amplify.partition t v ⟨_,p⟩ d m) w,
    fun _ b r => Amplify.gap t v ⟨_,p⟩ m b (j.bwd.trans r)⟩


theorem amplifyPower {K L o : V} (t : Basis B H) (u : Omega o)
    (b : L ≈ₛ K) (d : Doubles L)
    (w : Width (power L) T) (j : power L ≈ₛ T ⊗ B)
    (f : functions o T ≈ₛ T) (g : functions o H ≈ₛ H) :
    ∃ Y, PartitionOnPower K Y o := by
  have ij : power K ≈ₛ power L := ⟨powerLe b.bwd,powerLe b.fwd⟩
  have a := w.bound (w.wo.prod w.wo) ((prodLe w.le w.le).trans (powerSquare d))
  have h : nil ∈ power L := power_mem.mpr fun _ v => (not_nil _ v).elim
  have i := (show Inh (one : V) from ⟨nil,mem_one.mpr rfl⟩).up (w.bound wo_one (one_le h))
  exact amplify t u (ij.trans j) w.wo a i f g

end
end Material.Cardinals
