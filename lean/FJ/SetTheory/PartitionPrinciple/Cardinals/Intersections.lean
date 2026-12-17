import FJ.SetTheory.PartitionPrinciple.Cardinals.Invariants

/-! The upper bound on an H-block in Theorem 15.4. Disjoint
B-rows are detected by large intersections, and those intersections
can all be transported over a single wellorderable set of indices. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I A B H W a b c d e f S T : V} {F G : V → V}

def LargeFibre (B H : V) : Prop :=
  ∀ (F : V → V), Fn F → (∀ x, x ∈ B → F x ∈ H) → ∃ i, i ∈ H ∧ H ≼ row B F i

omit [Sets V] in
theorem tagAt (u : Fn F) {z : V} (n : z ∈ total I F) :
    left z ∈ I ∧ right z ∈ F (left z) ∧ pair (left z) (right z) = z := by
  obtain ⟨_,_,p,q,rfl⟩ := (mem_total u).mp n
  simp [p,q]

theorem injectionAt (g : Fn G) (h : ∀ x, x ∈ X → G x ∈ Y) (m : ∀ x y,
    x ∈ X → y ∈ X → G x = G y → x = y) : ∃ r, Injection (el X) (el Y) r ∧
      ∀ x, x ∈ X → ev r x = G x := by
  obtain ⟨r,_,k,q⟩ := into (A:=X) (B:=Y) g (fun a => h _ a)
  exact ⟨r,⟨k,fun _ _ _ u v => m _ _ (k.src u) (k.src v)
    (((q ..).mp u).2.symm.trans ((q ..).mp v).2)⟩,
    fun _ a => value k.unique ((q ..).mpr ⟨a,rfl⟩)⟩

theorem restrictCopies (ac : ChoiceWO V) (t : LargeFibre B H) (u : Fn F)
    (w : WO W) (j : W ⊗ B ≼ total H F) :
    ∃ T, WO T ∧ sub T H ∧ W ⊗ H ≼ total T F := by
  obtain ⟨f,_,k⟩ := j
  let R i x := left (ev f (pair i x))
  have r : Fn₂ R := fun i x => (fnEv f (i.pair x)).left
  let P i z := left z ∈ H ∧ Injection (el H) (el (row B (R i) (left z))) (right z)
  have p : Pred₂ P := by
    intro Γ ρ g h i z
    exact .and (z.left.mem (.const H)) ((Expr.const H).injects
      ((Expr.const B).cut (p:=fun s x => R (g s) x = left (h s))
        ((r i.prev .last).eq z.prev.left)) z.right)
  have a (i : V) (m : i ∈ W) : ∃ z, P i z := by
    obtain ⟨y,n,l,_,v⟩ := t (R i) (fun x => r (.const i) x) (fun _ h =>
      (tagAt u (at_val k.toMaps (product.mpr ⟨m,h⟩))).1)
    exact ⟨pair y l,by simpa [P] using And.intro n v⟩
  obtain ⟨q,s⟩ := w.choose ac p a
  let y i := left (ev q i)
  let g i := right (ev q i)
  have dy : Fn y := fun i => (fnEv q i).left
  have dg : Fn g := fun i => (fnEv q i).right
  let T := image W y
  have hit {i x : V} (m : i ∈ W) (v : x ∈ H) :
      ev (g i) x ∈ B ∧ R i (ev (g i) x) = y i :=
    (mem_row (F:=R i) (fun x => r (.const i) x)).mp (at_val (s _ m).2.toMaps v)
  refine ⟨T,w.image dy,subImage dy (fun _ m => (s _ m).1),?_⟩
  apply embed (f:=fun z => ev f (pair (left z) (ev (g (left z)) (right z))))
    (fun z => fnEv f (z.left.pair ((dg z.left).ev z.right)))
  · intro _ e
    obtain ⟨i,x,m,v,rfl⟩ := prod_mem.mp e
    rw [left_pair,right_pair]
    have h := tagAt u (at_val k.toMaps (product.mpr ⟨m,(hit m v).1⟩))
    exact (mem_total u).mpr ⟨_,_,(mem_image dy).mpr ⟨i,m,(hit m v).2⟩,h.2.1,h.2.2.symm⟩
  intro _ _ e h z
  obtain ⟨_,_,m,v,rfl⟩ := prod_mem.mp e
  obtain ⟨_,_,n,l,rfl⟩ := prod_mem.mp h
  simp only [left_pair,right_pair] at z
  have q' := pair_eq (cancel k (product.mpr ⟨m,(hit m v).1⟩)
    (product.mpr ⟨n,(hit n l).1⟩) z)
  cases q'.1
  exact congrArg _ (cancel (s _ m).2 v l q'.2)

theorem restrictBound (t : Basis B H) (h : LargeFibre B H) (p : Profile B H A a b c)
    (u : Fn F) (k : ∀ i, i ∈ H → F i ≈ₛ A) (w : WO W) (j : W ⊗ B ≼ total H F) :
    W ≼ b := by
  obtain ⟨_,m⟩ := width t.seed H
  obtain ⟨T,o,s,e⟩ := restrictCopies t.ac h u w j
  have g := totalLe o t.ac u (fnConst A) fun i v => (k _ (s i v)).fwd
  rw [const_total] at g
  have l := (p.scaleMid t m o).bound w (e.trans g)
  exact l.trans ((prodLe (m.bound o (sub_le s)) (le_refl _)).trans
    ((swapLe _ _).trans (p.mid.stable m.wo (t.mh m))))

end
end Material.Cardinals
