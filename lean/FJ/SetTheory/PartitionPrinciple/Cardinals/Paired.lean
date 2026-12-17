import FJ.SetTheory.PartitionPrinciple.Cardinals.Interval

/-! Theorem 15.2. A shared first and second coordinate gives the
same fixed assignment on both sides. One extra row accounts for
the common wellordered part. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B H W X Y I a b c d e f : V}

def Paired (X Y : V) : Prop :=
  ∃ I f g U W, indexed I f ∧ indexed I g ∧
    (∀ i s t, edge f i s → edge g i t → bijects s t) ∧
    sumOf I f U ∧ sumOf I g W ∧ bijects U X ∧ bijects W Y

theorem asPaired {F : V → V} (h : Realizes I F X) (k : Realizes I F Y) : Paired X Y := by
  obtain ⟨p,j,u,v⟩ := Realizes.graph.mp h
  obtain ⟨q,l,s,t⟩ := Realizes.graph.mp k
  refine ⟨I,p,q,_,_,j,l,?_,sumGraph (fnEv p) (readGraph j),
    sumGraph (fnEv q) (readGraph l),v.bij,t.bij⟩
  intro i _ _ r g
  obtain ⟨m,rfl⟩ := (readGraph j ..).mp r
  cases ((readGraph l ..).mp g).2
  exact ((u i m).trans (s i m).symm).bij

theorem realizePair (h : Paired X Y) :
    ∃ I F, Fn F ∧ Realizes I F X ∧ Realizes I F Y := by
  obtain ⟨I,p,q,U,W,j,l,k,s,t,m,n⟩ := h
  rw [sumEq j s] at m
  rw [sumEq l t] at n
  refine ⟨I,ev p,fnEv p,⟨_,fnEv p,fun _ _ => .refl _,ofBij m⟩,ev q,fnEv q,?_,ofBij n⟩
  intro i a
  exact (ofBij (k _ _ _ ((readGraph j ..).mpr ⟨a,rfl⟩)
    ((readGraph l ..).mpr ⟨a,rfl⟩))).symm

def assignment (a H : V) := casesOn (fun _ => a) (fun _ => H)

theorem fixedRows (t : Basis B H) (h : LargeFibre B H)
    (o : WO b) (u : c ≼ b) (a : V) :
    Realizes (one ⊕ₛ b ⊗ H) (assignment a H) (normal H B a b c) := by
  obtain ⟨_,_,_,p⟩ := t.profile H
  have j := p.mid.bound wo_one (one_prod H).fwd
  obtain ⟨_,v⟩ := (show Inh (one : V) from ⟨nil,mem_one.mpr rfl⟩).up j
  have s := repeatBlock t.ac o (parentSpectrum t h p)
  have e := (assoc b H H).trans ((Same.refl _).prod t.hh)
  have g := (s.realize (u.trans (coord₁ v))).move (e.plus (.refl _))
  have w := (woBlock t a wo_one).base.move (one_prod a)
  exact w.plus g

theorem pairTest (t : Basis B H) (h : LargeFibre B H)
    (p : Profile B H X a b c) (q : Profile B H Y d e f) :
    Paired X Y ↔ a ≈ₛ d ∧ b ≈ₛ e := by
  constructor
  · intro k
    obtain ⟨I,_,g,o,j⟩ := realizePair k
    obtain ⟨_,_,s⟩ := allPrescriptions t h I g
    exact s.firstTwo t p q o j
  rintro ⟨i,j⟩
  have q' := q.replace i.symm j.symm (.refl _)
  exact asPaired ((fixedRows t h p.mid.wo (p.top_le t) a).move p.nf.symm)
    ((fixedRows t h p.mid.wo (q'.top_le t) a).move q'.nf.symm)

end
end Material.Cardinals
