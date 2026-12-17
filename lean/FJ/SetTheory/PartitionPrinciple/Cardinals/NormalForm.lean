import FJ.SetTheory.PartitionPrinciple.Cardinals.Presentation

/-! Proposition 15.1. Multiplicities are characterized intrinsically
by maximal wellordered families of pairwise disjoint copies. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I A B H W a b c d e f S T : V}

/-- Every row meets the second summand. The width of this summand
bounds the row count. The reverse inequality follows from absorption. -/
theorem countRows (pp : PP V) (p : X ≈ₛ S ⊕ₛ T) (n : ¬A ≼ S) (w : Width T W)
    (absorb : T ⊗ A ≼ T) : Copies X A W := by
  refine ⟨w.wo,((prodLe w.le (le_refl A)).trans absorb).trans
    ((inrLe _ _).trans p.bwd),?_⟩
  intro U o h
  apply w.bound o
  have h' : total U (fun _ => A) ≼ X := by rwa [const_total]
  exact lowerByRows pp (p.fwd.trans (plusComm _ _).fwd) (fnConst A) h' (fun _ _ => n)

structure Profile (B H X d e f : V) : Prop where
  width : Width X d
  mid : Copies X H e
  top : Copies X B f
  nf : X ≈ₛ normal H B d e f

namespace Presentation
variable (p : Presentation B H X a b c) (t : Basis B H) (m : Width H W)

include p t m
theorem first : Width X (a ⊕ₛ (b ⊗ W) ⊕ₛ (c ⊗ W)) :=
  (boundPlus (woWidth p.ord) (boundPlus (boundProd (woWidth p.mid) m)
    (boundProd (woWidth p.top) (t.widthB m)))).move p.eqv.symm

theorem second : Copies X H ((b ⊗ W) ⊕ₛ c ⊗ W) := by
  apply countRows t.pp p.eqv (fun h => t.nw (p.ord.down h))
    (boundPlus (boundProd (woWidth p.mid) m)
      (boundProd (woWidth p.top) (t.widthB m)))
  exact (timesPlus _ _ _).fwd.trans (plusLe
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _) t.hh.fwd))
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _)
      ((prodLe (le_refl _) t.hb).trans t.square))))

theorem third : Copies X B (c ⊗ W) :=
  countRows t.pp p.reorder (t.gapPlus p.ord p.mid) (boundProd (woWidth p.top) (t.widthB m))
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _) t.square))

theorem profile :
    Profile B H X (a ⊕ₛ b ⊗ W ⊕ₛ c ⊗ W) (b ⊗ W ⊕ₛ c ⊗ W) (c ⊗ W) := by
  let R := b ⊗ H ⊕ₛ c ⊗ B
  let D := b ⊗ W ⊕ₛ c ⊗ W
  have u := p.first t m
  have v := p.second t m
  have k := p.third t m
  have i : b ≼ D := by
    obtain ⟨_,h⟩ := t.hm m
    exact (coord₁ h).trans (inlLe _ _)
  have j : c ≼ c ⊗ W := by
    obtain ⟨_,h⟩ := t.hm m
    exact coord₁ h
  have r : Doubles R := (t.dh.prod b).plus (t.db.prod c)
  have e : D ≼ R := plusLe (prodLe (le_refl _) m.le)
    (prodLe (le_refl _) (t.widthB m).le)
  have g : D ⊗ H ≼ R :=
    (timesPlus _ _ _).fwd.trans (plusLe
      ((assoc _ _ _).fwd.trans (prodLe (le_refl _) (t.mh m)))
      ((assoc _ _ _).fwd.trans (prodLe (le_refl _) ((t.mh m).trans t.hb))))
  have l : (c ⊗ W) ⊗ B ≼ R :=
    ((assoc _ _ _).fwd.trans (prodLe (le_refl _) (t.mb m))).trans (inrLe _ _)
  refine ⟨u,v,k,⟨p.eqv.fwd.trans (normalLe (inlLe _ _) i j),?_⟩⟩
  apply Material.embeds.trans _ p.eqv.bwd
  exact (plusAssoc _ _ _).fwd.trans (plusLe (le_refl _) (r.add e (r.add g l)))

end Presentation

theorem Basis.profile (t : Basis B H) (X : V) : ∃ d e f, Profile B H X d e f := by
  obtain ⟨_,_,_,p⟩ := t.present X
  obtain ⟨_,m⟩ := Cardinals.width t.seed H
  exact ⟨_,_,_,p.profile t m⟩

namespace Profile

theorem presentation (p : Profile B H X a b c) : Presentation B H X a b c :=
  ⟨p.width.wo,p.mid.wo,p.top.wo,p.nf⟩

theorem move (p : Profile B H X a b c) (h : X ≈ₛ Y) : Profile B H Y a b c :=
  ⟨p.width.move h,p.mid.move h,p.top.move h,h.symm.trans p.nf⟩

theorem compare (p : Profile B H X a b c) (q : Profile B H Y d e f) :
    X ≼ Y ↔ a ≼ d ∧ b ≼ e ∧ c ≼ f :=
  ⟨fun i => ⟨q.width.bound p.width.wo (p.width.le.trans i),
    q.mid.bound p.mid.wo (p.mid.le.trans i),q.top.bound p.top.wo (p.top.le.trans i)⟩,
   fun ⟨u,v,k⟩ => p.nf.fwd.trans ((normalLe u v k).trans q.nf.bwd)⟩

theorem same (p : Profile B H X a b c) (q : Profile B H Y d e f) :
    X ≈ₛ Y ↔ a ≈ₛ d ∧ b ≈ₛ e ∧ c ≈ₛ f := by
  constructor
  · intro h
    exact ⟨(p.width.move h).unique q.width,(p.mid.move h).unique q.mid,
      (p.top.move h).unique q.top⟩
  rintro ⟨i,j,k⟩
  exact ⟨(p.compare q).mpr ⟨i.fwd,j.fwd,k.fwd⟩,(q.compare p).mpr ⟨i.bwd,j.bwd,k.bwd⟩⟩

end Profile

end
end Material.Cardinals
