import FJ.Combinatorics.MaximalDeterminants.RowDeletion

/-! Products of full columns supported on a rectangle in one half. -/

namespace FJ.MaxDet.Design

variable {α : Type} {I U V : List α}

def colCut (U V : List α) : List (Column α) :=
  (pairs U V).map (fun xi => some (false,some xi.1,xi.2))

theorem colCut_unique (u : U.Nodup) (v : V.Nodup) : (colCut U V).Nodup :=
  nodup_map (by rintro ⟨i,j⟩ ⟨k,l⟩; simp) (pairs_nodup u v)

theorem colCut_sub (u : U ⊆ I) (v : V ⊆ I) : colCut U V ⊆ columns I := by
  intro j hj
  obtain ⟨⟨x,i⟩,e,rfl⟩ := List.mem_map.mp hj
  obtain ⟨p,q⟩ := mem_pairs.mp e
  exact vertex_mem.mpr (mem_pairs.mpr ⟨by simp,mem_pairs.mpr ⟨vertex_mem.mpr (u p),v q⟩⟩)

variable [DecidableEq α] {B : Matrix α α}

theorem top_strip (h : SkewCore I B) (o : U.length%2 = 1)
    (u : ∀ i ∈ I, prod U (fun x => signCore B x i) = 1)
    {j y i : α} (hj : j ∈ I) (hy : y ∈ I) (hi : i ∈ I) :
    prod U (fun x => upper B (j,y) (some x,i)) = -signCore B j i := by
  simp only [upper]
  by_cases q : i = j
  · subst i; simp only [signCore,skew_diag h hj,δ_self,Rat.zero_mul,Rat.add_zero,prod_one]; grind
  simp only [δ_zero q,Rat.zero_add]
  rw [prod_odd_mul (h.off _ hi _ hj q) o (u y hy),signCore,δ_zero (Ne.symm q)]
  have := h.skew i hi j hj; grind

theorem bottom_strip (h : SkewCore I B) (o : V.length%2 = 1)
    (v : ∀ i ∈ I, prod V (signCore B i) = 1)
    {b c : Option α} {x : α} (hb : b ∈ extend I) (hc : c ∈ extend I) (hx : x ∈ I) :
    prod V (fun i => half B 1 (b,c) (some x,i)) = -(match b with | none => 1 | some k => signCore B x k) := by
  have g : prod V (rect B c) = 1 := by
    cases c with
    | none => exact prod_one _
    | some i => exact v i (vertex_mem.mp hc)
  change prod V (fun i => δ b (some x)+1*(complete B b (some x)*rect B c i)) = _
  by_cases q : b = some x
  · subst b
    simp only [δ_self,complete,skew_diag h hx,Rat.zero_mul,Rat.mul_zero,Rat.add_zero,prod_one,
      rect,signCore]; grind
  simp only [δ_zero q,Rat.zero_add,Rat.one_mul]
  rw [prod_odd_mul ((core_skew h).off b hb _ (vertex_mem.mpr hx) q) o g]
  cases b with
  | none => simp [complete]
  | some i =>
    have n : i ≠ x := fun e => q (congrArg some e)
    simp only [complete,signCore,δ_zero (Ne.symm n)]
    have := h.skew i (vertex_mem.mp hb) x hx
    grind

theorem column_cut (h : SkewCore I B) (du : U.Nodup) (dv : V.Nodup)
    (su : U ⊆ I) (sv : V ⊆ I) (ou : U.length%2 = 1) (ov : V.length%2 = 1)
    (u : ∀ i ∈ I, prod U (fun x => signCore B x i) = 1)
    (v : ∀ i ∈ I, prod V (signCore B i) = 1) :
    Cut (transpose (matrix B)) (columns I) (rows I) (colCut U V) (U.length*V.length) (-1) := by
  refine ⟨colCut_unique du dv,colCut_sub su sv,by simp [colCut],?_⟩
  rintro (⟨j,y⟩|⟨b,c⟩) hi
  · obtain ⟨p,q⟩ := mem_pairs.mp (mem_left.mp hi)
    simp only [colCut,prod_map,prod_pairs,transpose,matrix]
    rw [prod_comm U V (fun x i => upper B (j,y) (some x,i)),
      prod_congr (fun i hi => top_strip h ou u p q (sv hi))]
    simpa only [Rat.neg_mul,Rat.one_mul] using
      prod_odd_mul (x := -1) (.inr rfl) ov (v j p)
  · obtain ⟨p,q⟩ := mem_pairs.mp (mem_right.mp hi)
    simp only [colCut,prod_map,prod_pairs,transpose,matrix,show pm false = 1 by rfl]
    rw [prod_congr (fun x hx => bottom_strip h ov v p q (su hx))]
    cases b with
    | none =>
      simp only [prod_const]; exact Sign.odd_pow (.inr rfl) ou
    | some k =>
      dsimp only
      simpa only [Rat.neg_mul,Rat.one_mul] using
        prod_odd_mul (x := -1) (.inr rfl) ou (u k (vertex_mem.mp p))

end FJ.MaxDet.Design
