import FJ.SetTheory.PartitionPrinciple.Cardinals.Regroup

/-! Identifying a set with the disjoint sum of its fibres, and
decomposing an internal subcardinal of a tagged product into its rows. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B X Y I f : V} {F G : V → V}

/-- Reversal on a definable subdomain. -/
theorem partialLe (pp : PP V) (d : Fn F) (h : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ F x = y) :
    Y ≼ X := by
  let P x := F x ∈ Y
  have p : Pred P := fun x => (d x).mem (.const Y)
  apply Material.embeds.trans _ (sub_le (A:=cut X P) fun _ m => ((mem_cut p).mp m).1)
  apply pp
  apply onto d (fun m => ((mem_cut p).mp m).2)
  intro y a
  obtain ⟨x,k,e⟩ := h y a
  exact ⟨x,(mem_cut p).mpr ⟨k,show F x ∈ Y from e.symm ▸ a⟩,e⟩

theorem seedBound (pp : PP V) (s : Seed B) (X : V) :
    ∃ I, WO I ∧ X ≼ I ⊗ B := by
  obtain ⟨I,l,g,k,_⟩ := s X
  refine ⟨I,⟨l,k.order⟩,partialLe pp (fnEv g) ?_⟩
  intro _ h
  obtain ⟨_,_,m,n,r⟩ := k.hits _ h
  exact ⟨_,product.mpr ⟨m,n⟩,value k.one r⟩

def row (X : V) (F : V → V) (i : V) := cut X (fun x => F x = i)

omit [Sets V] in
theorem fnRow (X : V) (d : Fn F) : Fn (row X F) := by
  intro Γ ρ x i
  exact (Expr.const X).cut (p:=fun s z => F z = x s)
    ((d .last).eq i.prev)

omit [Sets V] in
theorem mem_row {x i : V} (d : Fn F) : x ∈ row X F i ↔ x ∈ X ∧ F x = i :=
  mem_cut (p:=fun z => F z = i) fun z => (d z).eq (.const i)

theorem groupBy (d : Fn F) (h : ∀ x, x ∈ X → F x ∈ I) : X ≈ₛ total I (row X F) := by
  refine ⟨embed (f:=fun x => pair (F x) x) (fun x => (d x).pair x)
    (fun k => (tag (fnRow _ d)).mpr ⟨h _ k,(mem_row d).mpr ⟨k,rfl⟩⟩)
    (fun _ _ t => (pair_eq t).2),?_⟩
  apply embed (f:=right) (fun x => x.right)
  · intro _ b
    obtain ⟨_,_,_,e,rfl⟩ := (mem_total (fnRow _ d)).mp b
    rw [right_pair]
    exact ((mem_row d).mp e).1
  intro _ _ a b t
  obtain ⟨_,_,_,n,rfl⟩ := (mem_total (fnRow _ d)).mp a
  obtain ⟨_,_,_,m,rfl⟩ := (mem_total (fnRow _ d)).mp b
  rw [right_pair,right_pair] at t
  rw [← ((mem_row d).mp n).2,← ((mem_row d).mp m).2,t]

theorem slice (h : X ≼ I ⊗ B) :
    ∃ F, Fn F ∧ (∀ i, sub (F i) B) ∧ X ≈ₛ total I F := by
  obtain ⟨T,k,e⟩ := asSubset h
  let F i := cut B (fun b => pair i b ∈ T)
  have d : Fn F := by
    intro Γ ρ x i
    exact (Expr.const B).cut (p:=fun s b => pair (x s) b ∈ T)
      ((i.prev.pair .last).mem (.const T))
  have w (i b : V) : b ∈ F i ↔ b ∈ B ∧ pair i b ∈ T :=
    mem_cut (p:=fun v => pair i v ∈ T) (fun v => ((Expr.const i).pair v).mem (.const _))
  refine ⟨F,d,fun i b u => ((w ..).mp u).1,?_⟩
  have a : T = total I F := by
    apply Sets.ext
    intro z
    constructor
    · intro t
      obtain ⟨_,_,m,n,rfl⟩ := prod_mem.mp (k _ t)
      exact (tag d).mpr ⟨m,(w ..).mpr ⟨n,t⟩⟩
    intro t
    obtain ⟨_,_,_,n,rfl⟩ := (mem_total d).mp t
    exact ((w ..).mp n).2
  rwa [← a]

theorem lowerByRows (pp : PP V) (a : X ≼ A ⊕ₛ B) (d : Fn F) (e : total I F ≼ X)
    (h : ∀ i, i ∈ I → ¬ F i ≼ B) : I ≼ A := by
  obtain ⟨g,_,u⟩ := e.trans a
  let P (i y : V) := ∃ x, x ∈ F i ∧ ev g (pair i x) = pair nil y
  have p : Pred₂ P := fun i y => .ex (.and (Expr.last.mem (d i.prev))
    ((fnEv g (i.prev.pair .last)).eq ((Expr.const nil).pair y.prev)))
  have m (i : V) (k : i ∈ I) : ∃ y, y ∈ A ∧ P i y := by
    apply Classical.byContradiction
    intro n
    apply h i k
    have b {x : V} (v : x ∈ F i) :
        right (ev g (pair i x)) ∈ B ∧ ev g (pair i x) = pair one (right (ev g (pair i x))) := by
      rcases mem_plus.mp (at_val u.toMaps ((tag d).mpr ⟨k,v⟩)) with ⟨y,r,s⟩|⟨y,r,s⟩
      · exact (n ⟨y,r,x,v,s⟩).elim
      simp [s,r]
    exact embed (f:=fun x => right (ev g (pair i x)))
      (fun x => (fnEv g ((Expr.const i).pair x)).right) (fun v => (b v).1)
      (fun j l t => (pair_eq (cancel u ((tag d).mpr ⟨k,j⟩) ((tag d).mpr ⟨k,l⟩)
        ((b j).2.trans ((congrArg _ t).trans (b l).2.symm)))).2)
  let Q y i := i ∈ I ∧ P i y
  have unique {y i j} (v : Q y i) (w : Q y j) : i = j := by
    obtain ⟨s,_,k,t⟩ := v
    obtain ⟨l,_,p',r⟩ := w
    exact (pair_eq (cancel u ((tag d).mpr ⟨s,k⟩) ((tag d).mpr ⟨l,p'⟩)
      (t.trans r.symm))).1
  let R y := pick (Q y)
  have r : Fn R := by
    intro Γ ρ x y
    exact Expr.pick (p:=fun s i => Q (x s) i)
      (.and (Expr.last.mem (.const _)) (p .last y.prev)) (fun _ _ _ a b => unique a b)
  apply partialLe pp r
  intro i k
  obtain ⟨y,b,c⟩ := m i k
  exact ⟨y,b,pick_unique (p:=Q y) ⟨k,c⟩ fun _ z => unique z ⟨k,c⟩⟩

end
end Material.Cardinals
