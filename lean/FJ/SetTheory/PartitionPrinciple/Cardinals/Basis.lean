import FJ.SetTheory.PartitionPrinciple.Cardinals.Decomposition

/-! The hypotheses on the two nonwellorderable types used in §15.
Width here is the cardinal of a largest wellorderable subset and does
not depend on a choice of initial ordinal. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I A B H W : V}

def Projects (B H r : V) :=
  Maps (el B) (el H) r ∧ Onto (el H) r ∧
    ∀ i, i ∈ H → row B (ev r) i ≈ₛ H

omit [Sets V] in
theorem noPoints (h : ∀ x y, x ∈ X → y ∈ X → x = y) (a : Inh X) :
    ∃ x, X = two x x := by
  obtain ⟨x,m⟩ := a
  exact ⟨x,Base.zf.ext fun y => by simp only [mem_two,or_self]; exact
    ⟨fun b => h _ _ b m, fun e => e.symm ▸ m⟩⟩

omit [Sets V] in
theorem nonempty (n : ¬WO X) : Inh X :=
  Classical.byContradiction fun a => n (by rw [no_mem a]; exact wo_nil)

omit [Sets V] in
theorem nontrivial (n : ¬WO X) : ∃ x y, x ∈ X ∧ y ∈ X ∧ x ≠ y := by
  apply Classical.byContradiction
  intro q
  obtain ⟨x,r⟩ := noPoints (X:=X) (fun x y h k =>
    Classical.byContradiction (fun g => q ⟨x,y,h,k,g⟩)) (nonempty n)
  exact n (by rw [r]; exact wo_two _ _)

theorem BadProjection (p : BadPartition B H) : ∃ r, Projects B H r := by
  obtain ⟨r,_,m,t,b⟩ := p.2.1
  refine ⟨r,m,t,?_⟩
  intro i k
  obtain ⟨D,g,e⟩ := b i k
  have w : row B (ev r) i = D := by
    apply Sets.ext
    intro x
    rw [mem_row (fnEv r),g]
    exact ⟨fun ⟨u,v⟩ => v ▸ app m u,fun h => ⟨m.src h,value m.unique h⟩⟩
  rw [w]
  exact ofBij e

theorem projTotal {r : V} (p : Projects B H r) :
    B ≈ₛ total H (row B (ev r)) :=
  groupBy (fnEv r) (fun _ k => at_val p.1 k)

theorem noOrder (ac : ChoiceWO V) (p : BadPartition B H) : ¬WO H := by
  intro o
  obtain ⟨r,t⟩ := BadProjection p
  have i := totalSame o ac (fnRow B (fnEv r)) (fnConst H) t.2.2
  rw [const_total] at i
  exact p.2.2 ((projTotal t).fwd.trans i.fwd)

structure Basis (B H : V) : Prop where
  seed : Seed B
  pp : PP V
  partition : BadPartition B H
  square : B ⊗ B ≼ B
  classify : ∀ D, sub D B → WO D ∨ D ≈ₛ H ∨ D ≈ₛ B

namespace Basis
variable (b : Basis B H)
include b

omit [Base V] in
theorem ac : ChoiceWO V := b.seed.choiceWO

omit [Base V] in
theorem hh : H ⊗ H ≈ₛ H := ofBij b.partition.1

omit [Base V] in
theorem hb : H ≼ B := by
  obtain ⟨g,s,h,t,_⟩ := b.partition.2.1
  exact b.pp _ _ ⟨g,s,h,t⟩

theorem nw : ¬WO H := noOrder b.ac b.partition
theorem nwB : ¬WO B := fun h => b.nw (h.down b.hb)
theorem has : Inh H := nonempty b.nw
theorem hasB : Inh B := b.has.up b.hb

theorem dh : Doubles H := by
  obtain ⟨_,_,s,t,n⟩ := nontrivial b.nw
  exact (double s t n).trans b.hh.fwd

theorem db : Doubles B := by
  obtain ⟨_,_,s,t,n⟩ := nontrivial b.nwB
  exact (double s t n).trans b.square

omit [Base V] in
theorem gap (o : WO W) : ¬B ≼ W ⊗ H := by
  obtain ⟨l,a⟩ := o
  exact b.partition.noTags b.pp b.ac a

theorem widthB (m : Width H W) : Width B W := by
  obtain ⟨r,p⟩ := BadProjection b.partition
  have h := pairedWidth b.ac (W:=W) (I:=H) (F:=fun _ => H) (G:=row B (ev r))
    (fnConst H) (fnRow _ (fnEv r)) (fun i k => (p.2.2 i k).symm)
  rw [const_total] at h
  exact (h (m.move b.hh.symm)).move (projTotal p).symm

theorem mh (m : Width H W) : W ⊗ H ≼ H := (prodLe m.le (le_refl _)).trans b.hh.fwd

theorem mb (m : Width H W) : W ⊗ B ≼ B :=
  (prodLe (m.le.trans b.hb) (le_refl _)).trans b.square

theorem mm (m : Width H W) : W ⊗ W ≼ W :=
  m.bound (m.wo.prod m.wo) ((prodLe m.le m.le).trans b.hh.fwd)

theorem dm (m : Width H W) : Doubles W :=
  m.bound (m.wo.plus m.wo) (b.dh.add m.le m.le)

theorem hm (m : Width H W) : Inh W := by
  obtain ⟨_,h⟩ := b.has
  exact (show Inh (one : V) from ⟨nil,mem_one.mpr rfl⟩).up (m.bound wo_one (one_le h))

theorem gapPlus {A D : V} (a : WO A) (d : WO D) : ¬B ≼ A ⊕ₛ D ⊗ H := by
  obtain ⟨_,h⟩ := b.has
  intro k
  exact b.gap (a.plus d) (k.trans ((plusLe (coord₁ h) (le_refl _)).trans
    (timesPlus A D H).bwd))

end Basis

end
end Material.Cardinals
