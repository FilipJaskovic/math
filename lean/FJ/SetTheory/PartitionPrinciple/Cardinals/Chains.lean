import FJ.SetTheory.PartitionPrinciple.Cardinals.Growth
import FJ.SetTheory.PartitionPrinciple.Cardinals.Paired
import FJ.SetTheory.PartitionPrinciple.Cardinals.GraphFormulas

/-! Corollary 15.3. One internal graph gives the families on a
common index set for a chain of any prescribed wellordered length. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B H W I J l R T r f g : V}

theorem repeatedProjection (t : Basis B H) (R : V) :
    Realizes (R ⊗ H) (fun _ => H) (R ⊗ B) := by
  obtain ⟨r,h⟩ := BadProjection t.partition
  let D := row B (ev r)
  let G z := D (right z)
  have d : Fn D := fnRow B (fnEv r)
  have e : Fn G := fun z => d z.right
  have q : total (R ⊗ H) G ≈ₛ R ⊗ total H D := by
    have a := over e (K:=fun _ => H) (fnConst H) R
    simp only [G,right_pair,const_total] at a
    exact a
  refine ⟨G,e,?_,q.trans ((Same.refl _).prod (projTotal h).symm)⟩
  intro _ k
  obtain ⟨_,_,_,a,rfl⟩ := prod_mem.mp k
  simpa [G] using h.2.2 _ a

theorem chainElement (t : Basis B H) (m : Width H W) (o : WO T)
    (s : WO R) (a : W ≼ R) (b : R ≼ T) :
    Realizes (T ⊗ H) (fun _ => H) (T ⊗ H ⊕ₛ R ⊗ B) ∧
    Copies (T ⊗ H ⊕ₛ R ⊗ B) B R := by
  have d := (t.double m o (a.trans b)).absorb b
  have q : (T ⊗ H) ⊕ₛ R ⊗ H ≈ₛ T ⊗ H :=
    (timesPlus _ _ _).symm.trans (d.prod (.refl _))
  have e : Realizes (T ⊗ H) (fun _ => H) (T ⊗ H) := by
    refine ⟨_,fnConst H,fun _ _ => .refl _,?_⟩
    rw [const_total]
    exact (assoc _ _ _).trans ((Same.refl _).prod t.hh)
  obtain ⟨_,i⟩ := t.hm m
  exact ⟨(moveIndex q).mp ((e.plus (repeatedProjection t R)).change
    (fun _ _ => by simp [casesOn]; exact .refl _)),countRows t.pp (.refl _) (t.gap o)
    ((boundProd (woWidth s) (t.widthB m)).replace ⟨t.scale m s a,coord₁ i⟩)
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _) t.square))⟩

theorem oftenLarger (s : Seed B) (o : OrderOn I l) (m : WO W) :
    ∃ T r, WO T ∧
      (∀ i, i ∈ I → WO (ev r i) ∧ W ≼ ev r i ∧ ev r i ≼ T) ∧
      ∀ i j, i ∈ I → j ∈ seg I l i → ev r j ≼ ev r i ∧ ¬ev r i ≼ ev r j := by
  obtain ⟨r,u,v⟩ := grow s o m
  have w : WO I := ⟨l,o⟩
  exact ⟨_,r,w.total s.choiceWO (fnEv r) (fun _ a => (u _ a).1),
    fun _ a => ⟨(u _ a).1,(u _ a).2,rowLe (fnEv r) a⟩,v⟩

def Chain (I l J H g : V) : Prop :=
  indexed I g ∧
  (∀ i, i ∈ I → indexed J (ev g i) ∧ ∀ j, j ∈ J → bijects (ev (ev g i) j) H) ∧
  ∀ i j X Y, i ∈ I → j ∈ seg I l i → sumOf J (ev g j) X → sumOf J (ev g i) Y →
    X ≼ Y ∧ ¬Y ≼ X

theorem longChains (t : Basis B H) (o : OrderOn I l) : ∃ J g, Chain I l J H g := by
  obtain ⟨_,m⟩ := width t.seed H
  obtain ⟨T,r,a,u,v⟩ := oftenLarger t.seed o m.wo
  let J := T ⊗ H
  let C i := J ⊕ₛ ev r i ⊗ B
  have c : Fn C := fun i => (Expr.const J).plus ((fnEv r i).prod (.const B))
  let P i f := indexed J f ∧ (∀ j, j ∈ J → ev f j ≈ₛ H) ∧ total J (ev f) ≈ₛ C i
  have p : Pred₂ P := by
    intro Γ ρ x y i f
    exact .and ((Expr.const J).indexed f) (.and (.all (.imp (Expr.last.mem (.const J)) ((f.prev.ev .last).same (.const H))))
      (((Expr.const J).total (f:=fun s => ev (y s)) (f.prev.ev .last)).same (c i)))
  have w : WO I := ⟨l,o⟩
  have ex (i : V) (n : i ∈ I) : Realizes J (fun _ => H) (C i) ∧ Copies (C i) B (ev r i) :=
    chainElement t m a (u _ n).1 (u _ n).2.1 (u _ n).2.2
  obtain ⟨q,k⟩ := w.choose t.ac p (fun i n => by
    obtain ⟨f,l,b,h⟩ := Realizes.graph.mp (ex i n).1
    exact ⟨f,l,b,h⟩)
  obtain ⟨g,h,b⟩ := graphOf I (fnEv q)
  have eqv (i X : V) (n : i ∈ I) (s : sumOf J (ev g i) X) : X ≈ₛ C i := by
    rw [b _ n] at s
    rw [sumEq (k _ n).1 s]
    exact (k _ n).2.2
  refine ⟨J,g,h,?_,?_⟩
  · intro i n
    rw [b _ n]
    exact ⟨(k _ n).1,fun j a => ((k _ n).2.1 j a).bij⟩
  intro i j X Y n z s p
  have d := (mem_seg.mp z).1
  have x := eqv j X d s
  have y := eqv i Y n p
  have r := v _ _ n z
  exact ⟨x.fwd.trans ((plusLe (le_refl _) (prodLe r.1 (le_refl _))).trans y.bwd),
    fun m => r.2 ((ex i n).2.mono (ex j d).2 (y.bwd.trans (m.trans x.fwd)))⟩

end
end Material.Cardinals
