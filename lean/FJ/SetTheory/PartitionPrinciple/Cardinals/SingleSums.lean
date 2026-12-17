import FJ.SetTheory.PartitionPrinciple.Cardinals.SingleAbsorption

/-! Uniqueness of sums for one homogeneous seed. Remove the wellorderable
set of indices meeting the wellorderable summand in a presentation of the
first total. On the remaining rows it suffices to compare widths. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {S X Y I J W : V} {F G : V → V}
namespace Homogeneous
variable (h : Homogeneous S) (n : ¬WO S)
include h n

theorem bound (l : ∀ A, WO A → A ≼ Y → A ≼ W) :
    Y ≼ W ⊗ S := by
  obtain ⟨A,I,o,r,g⟩ := h.present Y
  obtain ⟨_,m⟩ := nonempty n
  have b := l A o ((inlLe _ _).trans g.bwd)
  have c := l I r ((coord₁ m).trans ((inrLe _ _).trans g.bwd))
  exact g.fwd.trans (((h.doubles n).prod W).add (b.trans (coord₁ m)) (prodLe c (le_refl _)))

theorem boundedRows (j : WO J) (d : Fn F) (e : Fn G)
    (v : ∀ i, i ∈ I → F i ≼ G i) (k : total I G ≼ J ⊗ S) :
    total I F ≼ J ⊗ S := by
  obtain ⟨W,w⟩ := width h.seed S
  have m := boundProd (woWidth j) w
  have l := h.bound n (W:=J ⊗ W) (Y:=total I F) fun _ o a =>
    m.bound o ((transfer h.seed.choiceWO d e v o a).trans k)
  exact l.trans ((assoc J W S).fwd.trans (prodLe (le_refl _) (h.absorb n w.wo w.le)))

theorem compare (d : Fn F) (e : Fn G) (v : ∀ i, i ∈ I → F i ≼ G i) :
    total I F ≼ total I G := by
  obtain ⟨A,J,o,j,g⟩ := h.present (total I G)
  obtain ⟨r,_,k,t⟩ := g.symm.bij
  obtain ⟨s,m,_,z⟩ := inverse k t
  let f x := left (ev r (pair nil x))
  have a : Fn f := fun x => (fnEv r ((Expr.const nil).pair x)).left
  let P i := i ∈ image A f
  have p : Pred P := fun i => i.mem (.const _)
  have q : Pred (fun i => ¬P i) := fun i => .neg (p i)
  have u : WO (cut I P) := (o.image a).subset fun _ k => ((mem_cut p).mp k).2
  have b := (totalLe u h.seed.choiceWO d e (fun _ w => v _ ((mem_cut p).mp w).1)).trans
    (inclLe e (I:=I) (fun _ w => ((mem_cut p).mp w).1))
  let D := cut I (fun i => ¬P i)
  have good (x : V) (a' : x ∈ total D G) :
      x ∈ total I G ∧ right (ev s x) ∈ J ⊗ S ∧ ev s x = pair one (right (ev s x)) := by
    obtain ⟨i,y,t,b,rfl⟩ := (mem_total e).mp a'
    obtain ⟨l,w⟩ := (mem_cut q).mp t
    have v := (tag e).mpr ⟨l,b⟩
    refine ⟨v,?_⟩
    rcases mem_plus.mp (at_val m.toMaps v) with ⟨c,h',r'⟩|⟨c,h',r'⟩
    · have u := z _ v
      rw [r'] at u
      exact (w ((mem_image a).mpr ⟨_,h',by simp only [f,u,left_pair]⟩)).elim
    simp only [r',right_pair,h',and_self]
  have c : total D G ≼ J ⊗ S := by
    refine embed (f:=fun x => right (ev s x)) (fun x => (fnEv s x).right)
      (fun b => (good _ b).2.1) ?_
    intro x y b' c' w
    exact cancel m (good _ b').1 (good _ c').1
      ((good _ b').2.2.trans ((congrArg (pair one) w).trans (good _ c').2.2.symm))
  have l := h.boundedRows n j d e (fun _ w => v _ ((mem_cut q).mp w).1) c
  exact (splitTotal p d I).fwd.trans ((plusLe (b.trans g.fwd) l).trans
    ((plusAssoc A _ _).fwd.trans ((plusLe (le_refl _) ((h.doubles n).prod J)).trans g.bwd)))

omit n in
theorem dominate (d : Fn F) (e : Fn G) (v : ∀ i, i ∈ I → F i ≼ G i) :
    total I F ≼ total I G := by
  by_cases a : WO S
  · obtain ⟨_,o,j⟩ := seedBound h.pp h.seed I
    exact totalLe ((o.prod a).down j) h.seed.choiceWO d e v
  exact h.compare a d e v

omit n in
theorem sums : FB V := by
  intro I f g X Y w t v a b
  rw [sumEq w a,sumEq t b]
  have k (i : V) (m : i ∈ I) : ev f i ≈ₛ ev g i :=
    ofBij (v _ _ _ ((readGraph w ..).mpr ⟨m,rfl⟩) ((readGraph t ..).mpr ⟨m,rfl⟩))
  exact Same.bij ⟨h.dominate (fnEv f) (fnEv g) (fun _ m => (k _ m).fwd),
    h.dominate (fnEv g) (fnEv f) (fun _ m => (k _ m).bwd)⟩
end Homogeneous

/-- Proposition 2.2, including the possibility that the seed itself is wellorderable. -/
theorem oneSort (ac : ChoiceWO V) (s : SVC S) (p : ImageLaw S) : FB V :=
  Homogeneous.sums ⟨s.seed ac,p.pp (s.seed ac),fun _ => p.subset⟩

/-- A width estimate for an arbitrary family with a common row bound. -/
theorem totalWidthBound {U T : V} (ac : ChoiceWO V) (w : Width I W)
    (d : Fn F) (a : ∀ i, i ∈ I → Width (F i) T) (o : WO U)
    (b : U ≼ total I F) : U ≼ W ⊗ T := by
  obtain ⟨J,u,s,f,_,j⟩ := occupied d o b
  let k x := left (ev f x)
  have l : Fn k := fun x => (fnEv f x).left
  have v (x : V) (m : x ∈ U) :
      k x ∈ J ∧ right (ev f x) ∈ F (k x) ∧ ev f x = pair (k x) (right (ev f x)) := by
    obtain ⟨i,y,r,t,e⟩ := (mem_total d).mp (at_val j.toMaps m)
    simp only [k,e,left_pair,right_pair,r,t,and_self]
  have e (i : V) (m : i ∈ J) : row U k i ≼ T := by
    apply (a _ (s i m)).bound (o.subset fun _ z => ((mem_row l).mp z).1)
    refine embed (f:=fun x => right (ev f x)) (fun x => (fnEv f x).right) ?_ ?_
    · intro x z
      obtain ⟨g,rfl⟩ := (mem_row l).mp z
      exact (v x g).2.1
    intro x y c b e
    obtain ⟨g,r⟩ := (mem_row l).mp c
    obtain ⟨g',r'⟩ := (mem_row l).mp b
    exact cancel j g g' ((v x g).2.2.trans
      ((pair_congr (r.trans r'.symm) e).trans (v y g').2.2.symm))
  have g := totalLe u ac (fnRow U l) (fnConst T) e
  rw [const_total] at g
  exact (groupBy l (fun x m => (v x m).1)).fwd.trans
    (g.trans (prodLe (w.bound u (sub_le s)) (le_refl _)))

/-- The constant-width formula of §2. With T nonempty, S × T absorbs
the wellordered width of S, so it also equals max(w(S),T) × S. -/
theorem Homogeneous.sumByWidth {T : V} (h : Homogeneous S) (n : ¬WO S)
    (d : Fn F) (a : ∀ i, i ∈ S → Width (F i) T) :
    total S F ≈ₛ T ⊗ S := by
  obtain ⟨_,w⟩ := width h.seed S
  have l := h.bound n (W:=_ ⊗ T) (Y:=total S F)
    (fun _ o b => totalWidthBound h.seed.choiceWO w d a o b)
  have r := h.dominate (fnConst T) d (fun _ m => (a _ m).le)
  rw [const_total] at r
  exact ⟨l.trans ((assoc _ _ _).fwd.trans ((cross _ _ _).fwd.trans
    (prodLe (le_refl _) (h.absorb n w.wo w.le)))),(swapLe _ _).trans r⟩

end
end Material.Cardinals
