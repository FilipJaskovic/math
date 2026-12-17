import FJ.SetTheory.PartitionPrinciple.Cardinals.Intersections

/-! The parent map in §4. Wellorderable sets of inputs may be multiplied by H
without producing a nonwellorderable image in the parents of the outputs. -/

namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {B H D r A : V}

def ParentControl (B H r : V) : Prop :=
  ∀ D, sub D B → ∀ F : V → V, Fn F → (∀ x, x ∈ D → F x ∈ H) →
    (∀ i, i ∈ H → WO (row D F i)) → WO (image D (ev r))

def HasSection (B r R : V) : Prop :=
  ∃ g, sub g (R ⊗ B) ∧ Maps (el R) (el B) g ∧
    ∀ y, y ∈ R → edge r (ev g y) y

/-- An arbitrary subset of a wellordered multiple may be the domain. -/
def BoundedParents (B H r : V) : Prop :=
  ∀ A, WO A → ∀ D, sub D (A ⊗ H) → ∀ g, Maps (el D) (el B) g →
    WO (image (image D (ev g)) (ev r))

def ParentBound (B H r : V) : Prop :=
  ∀ ⦃A D : V⦄, WO A → sub D B → D ≼ A ⊗ H → WO (image D (ev r))

theorem ParentControl.ordered (k : ParentControl B H r) (w : WO A)
    (s : sub D B) (b : D ≼ A ⊗ H) : WO (image D (ev r)) := by
  obtain ⟨f,_,t⟩ := b
  have e (x) (m : x ∈ D) : left (ev f x) ∈ A ∧ right (ev f x) ∈ H ∧
      pair (left (ev f x)) (right (ev f x)) = ev f x := by
    obtain ⟨i,y,p,q,l⟩ := prod_mem.mp (at_val t.toMaps m)
    rw [l]
    simp [p,q]
  have d : Fn (fun x => right (ev f x)) := fun x => (fnEv f x).right
  apply k D s _ d (fun x m => (e x m).2.1)
  intro i _
  apply w.down
  apply embed (f:=fun x => left (ev f x)) (fun x => (fnEv f x).left)
  · exact fun m => (e _ ((mem_row d).mp m).1).1
  intro x y u v q
  obtain ⟨a,c⟩ := (mem_row d).mp u
  obtain ⟨b,j⟩ := (mem_row d).mp v
  have p : ev f x = ev f y := by
    calc
      _ = pair (left (ev f x)) (right (ev f x)) := (e x a).2.2.symm
      _ = pair (left (ev f y)) (right (ev f y)) := by rw [q,c,j]
      _ = _ := (e y b).2.2
  exact t.inj (app t.toMaps a) (p.symm ▸ app t.toMaps b)

theorem ParentControl.bound (k : ParentControl B H r) : ParentBound B H r :=
  fun _ _ => k.ordered

theorem ParentBound.partial (k : ParentBound B H r) (pp : PP V) :
    BoundedParents B H r := by
  intro A w D s g t
  exact k w (subImage (fnEv g) (fun _ u => at_val t u))
    ((imageLe pp (fnEv g) D).trans (sub_le s))

theorem ParentBound.sections (k : ParentBound B H r) (b : Basis B H)
    (p : Maps (el B) (el H) r) (a : Onto (el H) r) {R : V} (s : sub R H) :
    HasSection B r R ↔ WO R := by
  constructor
  · rintro ⟨g,_,m,f⟩
    apply (k wo_one (subImage (fnEv g) (fun _ u => at_val m u))
      ((imageLe b.pp (fnEv g) R).trans ((sub_le s).trans (one_prod H).bwd))).subset
    intro y t
    exact (mem_image (fnEv r)).mpr ⟨ev g y,(mem_image (fnEv g)).mpr ⟨y,t,rfl⟩,
      (value p.unique (f y t)).symm⟩
  intro o
  have d : Pred₂ (fun y x => edge r x y) := fun y x => (Expr.const r).edge x y
  obtain ⟨g,j⟩ := o.choose b.ac d (fun y t => a y (s _ t))
  obtain ⟨l,u,v,w⟩ := into (A:=R) (B:=B) (fnEv g) (fun t => p.src (j _ t))
  refine ⟨l,u,v,fun y t => ?_⟩
  rw [((w ..).mp (app v t)).2]
  exact j y t

theorem ParentControl.large (k : ParentControl B H r) (b : Basis B H)
    (p : Maps (el B) (el H) r) (a : Onto (el H) r) : LargeFibre B H := by
  intro F d m
  apply Classical.byContradiction
  intro n
  have z (i) (w : i ∈ H) : WO (row B F i) := by
    rcases b.classify _ (show sub (row B F i) B from fun _ l => ((mem_row d).mp l).1)
      with u|u|u
    · exact u
    · exact (n ⟨i,w,u.bwd⟩).elim
    exact (n ⟨i,w,b.hb.trans u.bwd⟩).elim
  apply b.nw
  apply (k _ (fun _ t => t) F d m z).subset
  intro y v
  obtain ⟨x,g⟩ := a y v
  exact (mem_image (fnEv r)).mpr ⟨x,p.src g,(value p.unique g).symm⟩

end
end Material.Cardinals
