import FJ.Combinatorics.MaximalDeterminants.RowExtras
import FJ.Combinatorics.MaximalDeterminants.Aligned

/-! A positive even strip and a switch that increases either strip by two. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I U V : List α} {B : Matrix α α}

theorem even_strip (h : SkewCore I B) (du : U.Nodup) (dv : V.Nodup)
    (su : U ⊆ I) (sv : V ⊆ I) (ou : U.length%2 = 1) (ev : V.length%2 = 0)
    (u : ∀ i ∈ I, prod U (fun x => signCore B x i) = 1)
    (v : ∀ i ∈ I, prod V (signCore B i) = 1) :
    Cut (transpose (matrix B)) (columns I) (rows I) (colCut U V) (U.length*V.length) 1 := by
  refine ⟨colCut_unique du dv,colCut_sub su sv,by simp [colCut],?_⟩
  rintro (⟨j,y⟩|⟨b,c⟩) hi
  · obtain ⟨p,q⟩ := mem_pairs.mp (mem_left.mp hi)
    simp only [colCut,prod_map,prod_pairs,transpose,matrix]
    rw [prod_comm U V (fun x i => upper B (j,y) (some x,i)),
      prod_congr (fun i hi => top_strip h ou u p q (sv hi))]
    have e := prod_times V (fun _ => -1) (signCore B j)
    rw [prod_const,Sign.even_pow (.inr rfl) ev,v _ p,Rat.one_mul] at e
    simpa only [Rat.neg_mul,Rat.one_mul] using e
  · obtain ⟨p,q⟩ := mem_pairs.mp (mem_right.mp hi)
    have g : prod V (rect B c) = 1 := by
      cases c with
      | none => exact prod_one _
      | some i => exact v i (vertex_mem.mp q)
    rw [colCut,prod_map,prod_pairs,prod_congr (g := fun _ => 1) (fun x hx => ?_),prod_one]
    change prod V (fun i => δ b (some x)+1*(complete B b (some x)*rect B c i)) = _
    by_cases z : b = some x
    · subst b
      simp only [δ_self,complete,skew_diag h (su hx),Rat.zero_mul,Rat.mul_zero,Rat.add_zero,prod_one]
    simp only [δ_zero z,Rat.zero_add,Rat.one_mul]
    rw [prod_times V (fun _ => complete B b (some x)) (rect B c),prod_const,
      Sign.even_pow ((core_skew h).off b p _ (vertex_mem.mpr (su hx)) z) ev,g,Rat.one_mul]

theorem same_group (h : SkewCore I B) {x i j : α} (hx : x ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    {r : Row α} (hr : r ∈ rows I) :
    matrix B r (some (false,some x,i)) = matrix B r (some (true,some x,i)) *
      (matrix B r (some (false,some x,j)) * matrix B r (some (true,some x,j))) := by
  cases r with
  | inl a =>
    have e := (upper_sign h _ (mem_left.mp hr) (some x,j)
        (mem_pairs.mpr ⟨vertex_mem.mpr hx,hj⟩)).square
    simp only [matrix,e,Rat.mul_one]
  | inr a =>
    obtain ⟨g,b⟩ := mem_pairs.mp (mem_right.mp hr)
    have c := core_skew h
    have t := (rect_signs h _ b i hi).square
    have v := (rect_signs h _ b j hj).square
    simp only [matrix,half,axis,lower,tensor,pm]
    by_cases z : a.1 = some x
    · rw [← z,c.self g,δ_self]; grind
    have q := (c.off _ g _ (vertex_mem.mpr hx) z).square
    rw [δ_zero z]; grind

omit [DecidableEq α] in
theorem colCut_mem {t : Bool} {x : Option α} {i : α} :
    some (t,x,i) ∈ colCut U V ↔ t = false ∧ x ∈ U.map some ∧ i ∈ V := by
  simp [colCut]; grind

private theorem erased_sub {Q : Type} [DecidableEq Q] {a : Q} {Z : List Q} : Z.erase a ⊆ Z :=
  List.erase_subset

theorem add_two (h : SkewCore I B) {n : Nat} {s : Rat}
    (b : Cut (transpose (matrix B)) (columns I) (rows I) (colCut U V) n s)
    (su : U ⊆ I) (sv : V ⊆ I) {x i j : α}
    (hx : x ∈ U) (hi : i ∈ V) (hj : j ∈ I) (nj : j ∉ V) :
    ∃ E, Cut (transpose (matrix B)) (columns I) (rows I) E (n+2) s ∧
      ∀ t y k, some (t,y,k) ∈ E → y ∈ U.map some := by
  classical
  have g : some (false,some x,i) ∈ colCut U V := by rw [colCut_mem]; simp [hx,hi]
  have z (t : Bool) {l} (hl : l ∈ I) : some (t,some x,l) ∈ columns I := by
    have := su hx; cases t <;> simp [columns,hl,this]
  have p := b.switch g (z true (sv hi)) (z false hj) (z true hj)
    (by simp [colCut_mem]) (by simp [colCut_mem,nj]) (by simp [colCut_mem])
    (by simp) (by simp; grind) (by simp)
    (fun _ hr => same_group h (su hx) (sv hi) hj hr)
  refine ⟨_,p,?_⟩
  intro t y k hy
  have u : some x ∈ U.map some := List.mem_map.mpr ⟨x,hx,rfl⟩
  simp only [List.mem_cons,Option.some.injEq,Prod.mk.injEq] at hy
  rcases hy with e|e|e|e
  · rw [e.2.1]; exact u
  · rw [e.2.1]; exact u
  · rw [e.2.1]; exact u
  exact (colCut_mem.mp (erased_sub e)).2.1

end FJ.MaxDet.Design
