import FJ.SetTheory.PartitionPrinciple.Cardinals.NormalForm

/-! The second and third coordinates are stable under multiplication
by the common width. They count exactly the nonwellorderable part
and the part above the lower type, respectively. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I A B H W a b c d e f S T : V}

omit [Base V] in
theorem Width.mono (p : Width X a) (q : Width Y d) (i : X ≼ Y) : a ≼ d :=
  q.bound p.wo (p.le.trans i)

omit [Base V] in
theorem Copies.mono (p : Copies X A b) (q : Copies Y A e) (i : X ≼ Y) : b ≼ e :=
  q.bound p.wo (p.le.trans i)

theorem Width.replace (p : Width X a) (i : a ≈ₛ d) : Width X d :=
  ⟨p.wo.down i.bwd,i.bwd.trans p.le,fun o j => (p.bound o j).trans i.fwd⟩

theorem Copies.replace (p : Copies X A a) (i : a ≈ₛ d) : Copies X A d :=
  ⟨p.wo.down i.bwd,(prodLe i.bwd (le_refl _)).trans p.le,fun o j => (p.bound o j).trans i.fwd⟩

omit [Base V] in
theorem Copies.below (p : Copies X A b) (q : Width X d) (h : Inh A) : b ≼ d := by
  obtain ⟨_,m⟩ := h
  exact q.bound p.wo ((coord₁ m).trans p.le)

theorem Copies.stable (p : Copies X A b) (o : WO W) (i : W ⊗ A ≼ A) :
    b ⊗ W ≼ b :=
  p.bound (p.wo.prod o) (((assoc _ _ _).fwd.trans (prodLe (le_refl _) i)).trans p.le)

theorem Copies.doubles (p : Copies X A b) (h : Doubles A) : Doubles b :=
  p.bound (p.wo.plus p.wo) ((timesPlus _ _ _).fwd.trans
    ((plusTimes _ _ _).bwd.trans ((prodLe (le_refl _) h).trans p.le)))

theorem Copies.atLeast (p : Copies X A b) (o : WO W) (i : W ⊗ A ≼ A) (h : Inh b) :
    W ≼ b := by
  obtain ⟨_,m⟩ := h
  exact (coord₂ m).trans (p.stable o i)

omit [Base V] in
theorem Copies.ifFits (p : Copies X A b) (o : WO W) (i : W ⊗ A ≼ A) (h : A ≼ X) :
    W ≼ b := p.bound o (i.trans h)

theorem Copies.drop (p : Copies X A b) (q : Copies X B c) (h : A ≼ B) : c ≼ b :=
  p.bound q.wo ((prodLe (le_refl _) h).trans q.le)

namespace Profile
variable (p : Profile B H X a b c) (t : Basis B H) (m : Width H W)

include p t
theorem mid_le : b ≼ a := p.mid.below p.width t.has

theorem top_le : c ≼ b := p.mid.drop p.top t.hb

theorem absorbMid : X ⊕ₛ b ⊗ H ≼ X := by
  have h := (t.dh.prod b).absorb (le_refl _)
  apply Material.embeds.trans (plusLe p.nf.fwd (le_refl _))
  apply Material.embeds.trans _ p.nf.bwd
  unfold normal
  exact (plusAssoc _ _ _).fwd.trans (plusLe (le_refl _)
    ((plusAssoc _ _ _).fwd.trans ((plusLe (le_refl _) (plusComm _ _).fwd).trans
      ((plusAssoc _ _ _).bwd.trans (plusLe h.fwd (le_refl _))))))

theorem absorbTop : X ⊕ₛ c ⊗ B ≼ X := by
  apply Material.embeds.trans (plusLe p.nf.fwd (le_refl _))
  apply Material.embeds.trans _ p.nf.bwd
  unfold normal
  exact (plusAssoc _ _ _).fwd.trans (plusLe (le_refl _)
    ((plusAssoc _ _ _).fwd.trans (plusLe (le_refl _) (t.db.prod c))))

include m

theorem midTail : Width (b ⊗ H ⊕ₛ c ⊗ B) b :=
  (boundPlus (boundProd (woWidth p.mid.wo) m) (boundProd (woWidth p.top.wo)
    (t.widthB m))).replace ((p.presentation.second t m).unique p.mid)

theorem topTail : Width (c ⊗ B) c :=
  (boundProd (woWidth p.top.wo) (t.widthB m)).replace
    ((p.presentation.third t m).unique p.top)

theorem scaleMid (o : WO I) : Copies (I ⊗ X) H (I ⊗ b) := by
  have u := ((Same.refl I).prod p.nf).trans (plusTimes _ _ _)
  have small := o.prod p.width.wo
  apply countRows t.pp u (fun i => t.nw (small.down i))
    (boundProd (woWidth o) (p.midTail t m))
  apply Material.embeds.trans (assoc _ _ _).fwd
  apply prodLe (le_refl _)
  exact (timesPlus _ _ _).fwd.trans (plusLe
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _) t.hh.fwd))
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _)
      ((prodLe (le_refl _) t.hb).trans t.square))))

end Profile

theorem factorWidth {K : V} (w : Width K W) (m : W ⊗ K ≼ K)
    (u : Inh K) (o : WO I) : Copies (I ⊗ K) K (I ⊗ W) := by
  have z := boundProd (woWidth o) w
  refine ⟨z.wo,(assoc _ _ _).fwd.trans (prodLe (le_refl _) m),?_⟩
  intro D a h
  obtain ⟨_,g⟩ := u
  exact z.bound a ((coord₁ g).trans h)

theorem normalSum (H B a b c d e f : V) :
    normal H B a b c ⊕ₛ normal H B d e f ≈ₛ normal H B (a ⊕ₛ d) (b ⊕ₛ e) (c ⊕ₛ f) :=
  (four _ _ _ _).trans ((Same.refl _).plus ((four _ _ _ _).trans
    ((timesPlus _ _ _).symm.plus (timesPlus _ _ _).symm)))

theorem Profile.plus (p : Profile B H X a b c) (q : Profile B H Y d e f) (t : Basis B H) :
    Profile B H (X ⊕ₛ Y) (a ⊕ₛ d) (b ⊕ₛ e) (c ⊕ₛ f) := by
  obtain ⟨_,m⟩ := Cardinals.width t.seed H
  have r : Presentation B H (X ⊕ₛ Y) (a ⊕ₛ d) (b ⊕ₛ e) (c ⊕ₛ f) :=
    ⟨p.width.wo.plus q.width.wo,p.mid.wo.plus q.mid.wo,p.top.wo.plus q.top.wo,
      (p.nf.plus q.nf).trans (normalSum ..)⟩
  have h := (p.presentation.second t m).unique p.mid
  have k := (q.presentation.second t m).unique q.mid
  have u := (p.presentation.third t m).unique p.top
  have v := (q.presentation.third t m).unique q.top
  exact ⟨boundPlus p.width q.width,
    (r.second t m).replace (((timesPlus _ _ _).plus (timesPlus _ _ _)).trans
      ((four _ _ _ _).trans (h.plus k))),
    (r.third t m).replace ((timesPlus _ _ _).trans (u.plus v)),r.eqv⟩

end
end Material.Cardinals
