import FJ.SetTheory.PartitionPrinciple.Cardinals.Blocks

/-! Joining wellordered lists of blocks, including the construction
of all intermediate sums. Choice is applied to graphs inside the model. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {T B H S : V} {K F G C M D : V → V}

def cutRows (M : V → V) (S t : V) := cut (M t) (fun z => pair t z ∈ S)

omit [Sets V] in
theorem fnCutRows (m : Fn M) (S : V) : Fn (cutRows M S) := by
  intro Γ ρ x v
  exact (m v).cut (p:=fun s z => pair (x s) z ∈ S)
    ((v.prev.pair .last).mem (.const S))

omit [Sets V] in
theorem memCutRows (M : V → V) (S t z : V) :
    z ∈ cutRows M S t ↔ z ∈ M t ∧ pair t z ∈ S :=
  mem_cut (p:=fun z => pair t z ∈ S) fun z => ((Expr.const t).pair z).mem (.const _)

omit [Sets V] in
theorem sumCuts (m : Fn M) (s : sub S (total T M)) : total T (cutRows M S) = S := by
  apply Base.zf.ext
  intro z
  constructor
  · intro u
    obtain ⟨t,x,_,k,rfl⟩ := (mem_total (fnCutRows m S)).mp u
    exact ((memCutRows M S t x).mp k).2
  intro u
  obtain ⟨_,_,a,b,rfl⟩ := (mem_total m).mp (s _ u)
  exact (tag (fnCutRows m S)).mpr ⟨a,(memCutRows ..).mpr ⟨b,u⟩⟩

theorem assemble (ac : ChoiceWO V) (o : WO T) (k : Fn K) (f : Fn F) (d : Fn D)
    (v : ∀ t, t ∈ T → Realizes (K t) (fun i => F (pair t i)) (D t)) :
    Realizes (total T K) F (total T D) := by
  let P t r := (∀ i, i ∈ K t → ev r i ≈ₛ F (pair t i)) ∧ total (K t) (ev r) ≈ₛ D t
  have p : Pred₂ P := by
    intro Γ ρ x y t r
    exact .and (.all (.imp (Expr.last.mem (k t.prev))
      ((r.prev.ev .last).same (f (t.prev.pair .last)))))
      (((k t).total (f:=fun s => ev (y s)) (r.prev.ev .last)).same (d t))
  obtain ⟨q,l⟩ := o.choose ac p (fun t i => by
    obtain ⟨r,_,a,b⟩ := Realizes.graph.mp (v t i)
    exact ⟨r,a,b⟩)
  let L z := ev (ev q (left z)) (right z)
  have g : Fn L := fun z => (fnEv q z.left).ev z.right
  let U t := total (K t) (fun i => L (pair t i))
  have u : Fn U := fnOver g k
  refine ⟨L,g,?_,(over g k T).trans (totalSame o ac u d ?_)⟩
  · intro _ e
    obtain ⟨_,_,a,b,rfl⟩ := (mem_total k).mp e
    simpa [L] using (l _ a).1 _ b
  intro t i
  have a : U t = total (K t) (ev (ev q t)) := by
    apply totalEq (tagFn g t) (fnEv _)
    intro _ _
    simp [L]
  change U t ≈ₛ _
  rw [a]
  exact (l _ i).2

omit [Base V] in
theorem fnProd (m : Fn M) (A : V) : Fn (fun t => M t ⊗ A) := fun t => (m t).prod (.const _)

theorem fnEndpoint (c : Fn C) (m : Fn M) (B : V) :
    Fn (fun t => C t ⊕ₛ M t ⊗ B) := fun t => (c t).plus ((m t).prod (.const _))

theorem totalEndpoint (c : Fn C) (m : Fn M) (B T : V) :
    total T (fun t => C t ⊕ₛ M t ⊗ B) ≈ₛ total T C ⊕ₛ total T M ⊗ B :=
  (totalPlus c (fnProd m B) T).trans ((Same.refl _).plus (totalProd m _ _))

theorem assembleSpectrum (ac : ChoiceWO V) (o : WO T) (k : Fn K) (f : Fn F) (c : Fn C)
    (m : Fn M) (v : ∀ t, t ∈ T → Spectrum B H (K t) (fun i => F (pair t i)) (C t) (M t)) :
    Spectrum B H (total T K) F (total T C) (total T M) := by
  refine ⟨o.total ac m (fun _ i => (v _ i).ord),?_,?_,?_,?_⟩
  · intro W w
    exact (totalProd m T W).bwd.trans
      (totalLe o ac (fnProd m W) m (fun t z => (v t z).scale w))
  · exact (totalProd m T H).bwd.trans
      (totalLe o ac (fnProd m H) c (fun t z => (v t z).inside))
  · intro G g h
    let L t := total (K t) (fun i => G (pair t i))
    have l : Fn L := fnOver g k
    have b (t : V) (j : t ∈ T) : C t ≼ L t ∧ L t ≼ C t ⊕ₛ M t ⊗ B :=
      (v t j).bounds (G:=fun i => G (pair t i)) (tagFn g t)
        fun i n => h _ ((tag k).mpr ⟨j,n⟩)
    have w := over g k T
    exact ⟨(totalLe o ac c l (fun _ i => (b _ i).1)).trans w.bwd,
      w.fwd.trans ((totalLe o ac l (fnEndpoint c m B) (fun _ i => (b _ i).2)).trans
        (totalEndpoint c m B T).fwd)⟩
  intro S s
  have z := totalEndpoint c (fnCutRows m S) B T
  rw [sumCuts m s] at z
  apply Realizes.move _ z
  apply assemble ac o k f (fnEndpoint c (fnCutRows m S) B)
  intro t b
  exact (v t b).attain _ (fun _ a => ((memCutRows ..).mp a).1)

end
end Material.Cardinals
