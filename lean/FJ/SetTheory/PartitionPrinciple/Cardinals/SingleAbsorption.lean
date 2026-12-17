import FJ.SetTheory.PartitionPrinciple.Cardinals.Homogeneous
import FJ.SetTheory.PartitionPrinciple.Cardinals.Intersections
import FJ.SetTheory.PartitionPrinciple.Cardinals.ChangeIndex

/-! A homogeneous seed absorbs every wellorderable subset of itself.
The two large-section arguments use only wellordered choice and PP. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {S I W X : V} {F : V → V}

theorem richCover (ac : ChoiceWO V) (pp : PP V) (n : ¬WO X) (d : Fn F)
    (o : WO I) (u : ∀ x, x ∈ X → ∃ i, i ∈ I ∧ x ∈ F i) :
    ∃ i, i ∈ I ∧ ¬WO (F i) := by
  apply Classical.byContradiction
  intro g
  have a := o.total ac d fun i k => Classical.byContradiction fun b => g ⟨i,k,b⟩
  apply n
  apply a.down
  apply partialLe pp (F:=right) (fun z => z.right)
  intro x m
  obtain ⟨i,w,t⟩ := u x m
  exact ⟨_,(tag d).mpr ⟨w,t⟩,right_pair i x⟩

namespace Homogeneous
variable (h : Homogeneous S) (n : ¬WO S)
include h n

theorem absorb (o : WO W) (w : W ≼ S) : W ⊗ S ≼ S := by
  obtain ⟨I,y,f,_,j⟩ := seedBound h.pp h.seed (S ⊗ S)
  let L (u x : V) := left (ev f (pair u x))
  have m : Fn₂ L := fun a b => (fnEv f (a.pair b)).left
  let T (i u : V) := row S (L u) i
  have d : Fn₂ T := by
    intro Γ ρ a b i u
    exact (Expr.const S).cut (p:=fun s x => L (b s) x = a s)
      ((m u.prev .last).eq i.prev)
  have e (u : V) : Fn (L u) := fun t => m (.const _) t
  let U i := cut S (fun u => ¬WO (T i u))
  have a : Fn U := by
    intro Γ ρ a i
    exact (Expr.const S).cut (p:=fun s u => ¬WO (T (a s) u)) (.neg (d i.prev .last).wo)
  have mem (i u : V) : u ∈ U i ↔ u ∈ S ∧ ¬WO (T i u) :=
    mem_cut (p:=fun u => ¬WO (T i u)) (fun u => .neg (d (.const _) u).wo)
  have covers (u : V) (l : u ∈ S) : ∃ i, i ∈ I ∧ u ∈ U i := by
    have t (x : V) (b : x ∈ S) : ∃ i, i ∈ I ∧ x ∈ T i u := by
      obtain ⟨i,z,v,_,r⟩ := prod_mem.mp (at_val j.toMaps (product.mpr ⟨l,b⟩))
      exact ⟨_,v,(mem_row (e u)).mpr ⟨b,by simp only [L,r,left_pair]⟩⟩
    obtain ⟨i,p,b⟩ := richCover h.seed.choiceWO h.pp n
      (F:=fun i => T i u) (fun i => d i (.const _)) y t
    exact ⟨_,p,(mem i u).mpr ⟨l,b⟩⟩
  obtain ⟨i,_,p⟩ := richCover h.seed.choiceWO h.pp n a y covers
  have b : sub (U i) S := fun u r => ((mem i u).mp r).1
  obtain ⟨r,_,k⟩ := w.trans (h.like _ b p).bwd
  have g : Fn (T i) := fun u => d (.const _) u
  have z : Fn (fun v => T i (ev r v)) := fun v => g (fnEv r v)
  have l := totalLe o h.seed.choiceWO (fnConst S) z (fun v t =>
    (h.like _ (fun _ s => ((mem_row (e _)).mp s).1)
      ((mem i _).mp (at_val k.toMaps t)).2).bwd)
  rw [const_total] at l
  apply (l.trans (reindexLe z g k (fun _ _ => rfl))).trans
  have each (v : V) (t : v ∈ total (U i) (T i)) :
      v ∈ S ⊗ S ∧ right (ev f v) ∈ S ∧ ev f v = pair i (right (ev f v)) := by
    obtain ⟨u,x,o,m,rfl⟩ := (mem_total g).mp t
    obtain ⟨c,q⟩ := (mem_row (e u)).mp m
    have p := product.mpr ⟨b _ o,c⟩
    obtain ⟨l,v,_,a,r⟩ := prod_mem.mp (at_val j.toMaps p)
    unfold L at q
    rw [r,left_pair] at q
    exact ⟨p,by rw [r,right_pair]; exact a,by rw [r,right_pair,q]⟩
  apply embed (f:=fun v => right (ev f v)) (fun v => (fnEv f v).right)
    (fun t => (each _ t).2.1)
  intro v u c t q
  exact cancel j (each v c).1 (each u t).1
    ((each _ c).2.2.trans ((congrArg (pair i) q).trans (each _ t).2.2.symm))

theorem doubles : Doubles S := by
  obtain ⟨x,y,a,b,u⟩ := nontrivial n
  have j : sub (two x y) S := by
    intro z v
    rcases mem_two.mp v with rfl|rfl
    · exact a
    exact b
  exact (double (mem_two.mpr (.inl rfl)) (mem_two.mpr (.inr rfl)) u).trans
    (h.absorb n (wo_two x y) (sub_le j))

end Homogeneous

end
end Material.Cardinals
