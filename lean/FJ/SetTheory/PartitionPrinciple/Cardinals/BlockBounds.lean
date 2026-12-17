import FJ.SetTheory.PartitionPrinciple.Cardinals.Intersections

/-! The two nonwellorderable blocks. The estimates also handle an
empty or wellorderable summand directly. No comparison of arbitrary
cardinals by choice occurs in the proof. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I K A B H W a b c d e f S T : V} {F G : V → V}

theorem Profile.belowTop (p : Profile B H X a b c) (t : Basis B H) :
    a ⊕ₛ b ⊗ H ≼ a ⊗ H := by
  obtain ⟨_,m⟩ := t.has
  exact (t.dh.prod a).add (coord₁ m) (prodLe (p.mid_le t) (le_refl _))

theorem Profile.bound (p : Profile B H X a b c) (t : Basis B H) : X ≼ a ⊗ B :=
  p.presentation.reorder.fwd.trans ((t.db.prod a).add
    ((p.belowTop t).trans (prodLe (le_refl _) t.hb))
    (prodLe ((p.top_le t).trans (p.mid_le t)) (le_refl _)))

theorem Profile.timesH (p : Profile B H X a b c) (t : Basis B H) :
    H ⊗ X ≈ₛ a ⊗ H ⊕ₛ c ⊗ B := by
  obtain ⟨_,m⟩ := t.has
  have v : H ⊗ (a ⊕ₛ b ⊗ H) ≼ a ⊗ H :=
    (prodLe (le_refl H) (p.belowTop t)).trans
      ((cross _ _ _).fwd.trans (prodLe (le_refl _) t.hh.fwd))
  have g : H ⊗ c ⊗ B ≼ c ⊗ B := (cross _ _ _).fwd.trans
    (prodLe (le_refl _) ((prodLe t.hb (le_refl _)).trans t.square))
  have k := ((Same.refl H).prod p.presentation.reorder).trans (plusTimes _ _ _)
  have j : a ≼ a ⊕ₛ b ⊗ H := inlLe _ _
  exact k.trans ⟨plusLe v g,plusLe ((swapLe _ _).trans (prodLe (le_refl _) j)) (coord₂ m)⟩

theorem rowWidth (ac : ChoiceWO V) (u : Fn F) (k : ∀ i, i ∈ K → F i ≈ₛ A)
    (q : Width K W) (p : Width A a) : Width (total K F) (W ⊗ a) := by
  apply pairedWidth ac (fnConst A) u (fun i m => (k _ m).symm)
  rw [const_total]
  exact boundProd q p

theorem scaledWidth (ac : ChoiceWO V) (u : Fn F) (k : ∀ i, i ∈ K → F i ≈ₛ A)
    (q : Width K W) (p : Width A a) (r : Width (total K F) d)
    (z : W ⊗ K ≼ K) : d ⊗ K ≼ K ⊗ A := by
  have l := r.unique (rowWidth ac u k q p)
  exact (prodLe l.fwd (le_refl _)).trans
    ((assoc _ _ _).fwd.trans ((cross _ _ _).fwd.trans
      ((prodLe p.le z).trans (swapLe _ _))))

theorem escape (pp : PP V) (u : Fn F) (k : ∀ i, i ∈ K → F i ≈ₛ A) (p : Width A a)
    (h : total K F ≈ₛ S ⊕ₛ T) (n : ¬K ≼ S) (w : Width T e) : a ≼ e := by
  apply Classical.byContradiction
  intro small
  exact n (lowerByRows pp h.fwd u (le_refl _) fun i l j =>
    small (p.mono w ((k i l).bwd.trans j)))

theorem childBlock (t : Basis B H) (u : Fn F) (k : ∀ i, i ∈ B → F i ≈ₛ A) :
    total B F ≈ₛ B ⊗ A := by
  obtain ⟨_,m⟩ := width t.seed H
  obtain ⟨_,p⟩ := width t.seed A
  obtain ⟨_,_,_,q⟩ := t.profile (total B F)
  have j := escape t.pp u k p q.presentation.reorder
    (t.gapPlus q.width.wo q.mid.wo) (q.topTail t m)
  refine ⟨(q.bound t).trans (scaledWidth t.ac u k (t.widthB m) p q.width (t.mb m)),?_⟩
  obtain ⟨_,_,_,r⟩ := t.profile A
  exact (prodLe (le_refl _) (r.bound t)).trans
    ((cross _ _ _).fwd.trans ((prodLe ((r.width.unique p).fwd.trans j) t.square).trans q.top.le))

theorem parentBlock (t : Basis B H) (h : LargeFibre B H)
    (p : Profile B H A a b c) (u : Fn F) (k : ∀ i, i ∈ H → F i ≈ₛ A) :
    H ⊗ A ≼ total H F ∧ total H F ≼ (H ⊗ A) ⊕ₛ b ⊗ B := by
  obtain ⟨_,m⟩ := width t.seed H
  obtain ⟨_,_,_,q⟩ := t.profile (total H F)
  have j := escape t.pp u k p.width q.nf (fun z => t.nw (q.width.wo.down z)) (q.midTail t m)
  have g := scaledWidth t.ac u k m p.width q.width (t.mh m)
  obtain ⟨y,r⟩ := t.has
  have l := (k y r).bwd.trans (rowLe u r)
  have v := restrictBound t h p u k q.top.wo q.top.le
  constructor
  · apply Material.embeds.trans (p.timesH t).fwd
    have top := p.top.mono q.top l
    exact (plusLe ((prodLe j (le_refl _)).trans q.mid.le)
      (prodLe top (le_refl _))).trans (q.absorbTop t)
  exact q.presentation.reorder.fwd.trans
    (plusLe ((q.belowTop t).trans g) (prodLe v (le_refl _)))

end
end Material.Cardinals
