import FJ.SetTheory.PartitionPrinciple.Cardinals.Constant

/-! Prescriptions with varying summands. Group indices according to
their cardinalities, using an internal wellordered set of labels. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {T B H I W a b c : V} {F G P A D E : V → V}

def lower (T I : V) (P A : V → V) := total T (fun t => row I P t ⊗ A t)
def capacity (T : V) (D E : V → V) := total T (fun t => D t ⊗ E t)

/-- A label t specifies the representative A t. The two multiplicities
are the numbers of H-copies in the set of indices and in the representative. -/
structure Prescription (H I : V) (F : V → V) (T : V) (P A D E : V → V) : Prop where
  ord : WO T
  label : Fn P
  rep : Fn A
  first : Fn D
  second : Fn E
  valid : ∀ i, i ∈ I → P i ∈ T
  assigned : ∀ i, i ∈ I → F i ≈ₛ A (P i)
  indices : ∀ t, t ∈ T → Copies (row I P t) H (D t)
  summands : ∀ t, t ∈ T → Copies (A t) H (E t)

theorem groupEquiv (d : Fn P) (k : ∀ i, i ∈ I → P i ∈ T) :
    ∃ r, Injection (el (total T (row I P))) (el I) r ∧ Onto (el I) r ∧
      ∀ z, z ∈ total T (row I P) → ev r z = right z := by
  have p : Fn (row I P) := fnRow I d
  let U := total T (row I P)
  have b {z : V} (m : z ∈ U) : right z ∈ I ∧ P (right z) = left z :=
    (mem_row d).mp (tagAt p m).2.1
  obtain ⟨r,a,h⟩ := injectionAt (X:=U) (Y:=I) (G:=right) (fun z => z.right)
    (fun _ m => (b m).1)
    (fun _ _ m n e => (tagAt p m).2.2.symm.trans
      ((pair_congr ((b m).2.symm.trans ((congrArg _ e).trans (b n).2)) e).trans
        (tagAt p n).2.2))
  refine ⟨r,a,?_,h⟩
  intro i m
  have g : pair (P i) i ∈ U := (tag p).mpr ⟨k _ m,(mem_row d).mpr ⟨m,rfl⟩⟩
  have v := app a.toMaps g
  rw [h _ g,right_pair] at v
  exact ⟨_,v⟩

theorem Prescription.spectrum (l : Prescription H I F T P A D E)
    (t : Basis B H) (h : LargeFibre B H) :
    Spectrum B H I F (lower T I P A) (capacity T D E) := by
  let K := row I P
  let C v := K v ⊗ A v
  let M v := D v ⊗ E v
  let L z := A (left z)
  have k : Fn K := fnRow I l.label
  have c : Fn C := fun x => (k x).prod (l.rep x)
  have m : Fn M := fun x => (l.first x).prod (l.second x)
  have g : Fn L := fun x => l.rep x.left
  have s (v : V) (j : v ∈ T) :
      Spectrum B H (K v) (fun i => L (pair v i)) (C v) (M v) := by
    simp only [L,left_pair]
    exact constantRange t h (l.indices _ j) (l.summands _ j)
  have z := assembleSpectrum t.ac l.ord k g c m s
  obtain ⟨_,a,b,d⟩ := groupEquiv l.label l.valid
  apply z.reindex a b
  intro x u
  have q := (mem_row l.label).mp (tagAt k u).2.1
  rw [d _ u]
  exact (l.assigned _ q.1).trans (by rw [q.2]; exact .refl _)

theorem chooseCounts (t : Basis B H) (o : WO T) (f : Fn F) :
    ∃ D, Fn D ∧ ∀ i, i ∈ T → Copies (F i) H (D i) := by
  let R i a := Copies (F i) H a
  have r : Pred₂ R := fun i a => (f i).copies (.const H) a
  obtain ⟨g,h⟩ := o.choose t.ac r (fun i _ => by
    obtain ⟨_,_,_,p⟩ := t.profile (F i)
    exact ⟨_,p.mid⟩)
  exact ⟨ev g,fnEv _,h⟩

theorem withCounts (t : Basis B H) (o : WO T) (p : Fn P) (a : Fn A)
    (h : ∀ i, i ∈ I → P i ∈ T) (k : ∀ i, i ∈ I → F i ≈ₛ A (P i)) :
    ∃ D E, Prescription H I F T P A D E := by
  obtain ⟨_,d,s⟩ := chooseCounts t o (fnRow I p)
  obtain ⟨_,e,q⟩ := chooseCounts t o a
  exact ⟨_,_,o,p,a,d,e,h,k,s,q⟩

end
end Material.Cardinals
