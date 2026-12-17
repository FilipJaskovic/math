import FJ.SetTheory.PartitionPrinciple.Cardinals.Basis

/-! An arbitrary set is a wellordered sum of singletons and
copies of the two types. The multiplicities need not yet be maximal. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I A B H W a b c : V}
variable {Γ : Type u} {ρ : Vars V Γ} {x y z : Γ → V}

def normal (H B a b c : V) := a ⊕ₛ (b ⊗ H) ⊕ₛ (c ⊗ B)

structure Presentation (B H X a b c : V) : Prop where
  ord : WO a
  mid : WO b
  top : WO c
  eqv : X ≈ₛ normal H B a b c

theorem Expr.normal (H B : V) (u : Expr ρ x) (v : Expr ρ y) (w : Expr ρ z) :
    Expr ρ (fun s => Cardinals.normal H B (x s) (y s) (z s)) :=
  u.plus ((v.prod (.const H)).plus (w.prod (.const B)))

theorem normalLe {d e f : V} (j : a ≼ d) (k : b ≼ e) (l : c ≼ f) :
    normal H B a b c ≼ normal H B d e f :=
  plusLe j (plusLe (prodLe k (le_refl _)) (prodLe l (le_refl _)))

open Classical in
theorem Basis.present (t : Basis B H) (X : V) :
    ∃ a b c, Presentation B H X a b c := by
  obtain ⟨I,o,j⟩ := seedBound t.pp t.seed X
  obtain ⟨F,d,s,u⟩ := slice j
  let L i := WO (F i)
  let M i := ¬ L i ∧ F i ≈ₛ H
  let R i := ¬ L i ∧ ¬ F i ≈ₛ H
  have l : Pred L := fun i => (d i).wo
  have m : Pred M := fun i => .and (.neg (l i)) ((d i).same (.const _))
  have r : Pred R := fun i => .and (.neg (l i)) (.neg ((d i).same (.const _)))
  let U i := if L i then F i else nil
  let D i := @ite V (M i) (Classical.propDecidable _) H nil
  let E i := @ite V (R i) (Classical.propDecidable _) B nil
  let G i := D i ⊕ₛ E i
  let T i := U i ⊕ₛ G i
  have v : Fn U := by
    intro Γ ρ x i
    exact Expr.branch (p:=fun s => L (x s)) (l i) (d i) (.const _)
  have w : Fn D := by
    intro Γ ρ x i
    letI : DecidablePred (fun s => M (x s)) := fun _ => Classical.propDecidable _
    exact Expr.branch (p:=fun s => M (x s)) (m i) (.const _) (.const _)
  have g : Fn E := by
    intro Γ ρ x i
    letI : DecidablePred (fun s => R (x s)) := fun _ => Classical.propDecidable _
    exact Expr.branch (p:=fun s => R (x s)) (r i) (.const _) (.const _)
  have p : Fn G := fun i => (w i).plus (g i)
  have q : Fn T := fun i => (v i).plus (p i)
  have h (i : V) (_ : i ∈ I) : F i ≈ₛ T i := by
    by_cases f : L i
    · simp only [T,U,G,D,E,M,R,f,if_true,not_true,false_and,if_false]
      exact (((Same.refl _).plus (plus_nil _)).trans (plus_nil _)).symm
    by_cases k : F i ≈ₛ H
    · simp only [T,U,G,D,E,M,R,f,k,not_false_eq_true,not_true,true_and,if_true,if_false]
      exact k.trans ((nil_plus _).trans (plus_nil _)).symm
    have z := ((t.classify _ (s i)).resolve_left f).resolve_left k
    simp only [T,U,G,D,E,M,R,f,k,not_false_eq_true,true_and,if_true,if_false]
    exact z.trans ((nil_plus _).trans (nil_plus _)).symm
  have un : WO (total I U) := o.total t.ac v fun i _ => by
    by_cases f : L i
    · simpa [U,f] using (show WO (F i) from f)
    simpa [U,f] using (wo_nil (V:=V))
  have y : total I D = cut I M ⊗ H :=
    (totalCut m (fnConst H) I).trans (const_total _ _)
  have z : total I E = cut I R ⊗ B :=
    (totalCut r (fnConst B) I).trans (const_total _ _)
  refine ⟨_,_,_,un,o.subset (A:=cut I M) (fun _ h => ((mem_cut m).mp h).1),
    o.subset (A:=cut I R) (fun _ h => ((mem_cut r).mp h).1),?_⟩
  have b := (totalPlus v p I).trans ((Same.refl _).plus (totalPlus w g I))
  rw [y,z] at b
  exact u.trans ((totalSame o t.ac d q h).trans b)

theorem Basis.contains (t : Basis B H) (n : ¬WO X) : H ≼ X := by
  obtain ⟨a,b,c,p⟩ := t.present X
  by_cases d : Inh b
  · obtain ⟨_,k⟩ := d
    exact (coord₂ k).trans ((inlLe _ _).trans ((inrLe _ _).trans p.eqv.bwd))
  by_cases e : Inh c
  · obtain ⟨_,k⟩ := e
    exact t.hb.trans ((coord₂ k).trans ((inrLe _ _).trans ((inrLe _ _).trans p.eqv.bwd)))
  apply False.elim
  apply n
  apply WO.down _ p.eqv.fwd
  rw [normal,no_mem d,no_mem e,nil_prod,nil_prod]
  exact p.ord.plus (wo_nil.plus wo_nil)

theorem Presentation.reorder (p : Presentation B H X a b c) :
    X ≈ₛ (a ⊕ₛ b ⊗ H) ⊕ₛ c ⊗ B :=
  p.eqv.trans (plusAssoc _ _ _).symm

end
end Material.Cardinals
