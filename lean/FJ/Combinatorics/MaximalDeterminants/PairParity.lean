import FJ.Combinatorics.MaximalDeterminants.EvenIndices

/-! Pairing and the parity of the number of pairs. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)}

theorem inside_slice (T : List (Item α)) (x : Option α) (j : α) :
    slice T Prod.snd (x,j) = slice (slice T block x) indexOf j := by
  unfold slice
  rw [List.filter_filter]
  congr 1
  funext v
  obtain ⟨i,u,v⟩ := v
  apply Bool.eq_iff_iff.mpr; simp [block,indexOf,and_comm]; grind

theorem two_copies (a : T.Nodup) {w : Side α}
    (e : (slice T Prod.snd w).length%2 = 0) :
    ∃ k, (slice T Prod.snd w).length = 2*k ∧ prod (slice T Prod.snd w) direction = (-1)^k := by
  let V := [(false,w),(true,w)]
  let G := slice T Prod.snd w
  have b : G ⊆ V := by
    rintro ⟨i,t⟩ ht
    have q : t = w := (mem_slice.mp ht).2
    subst t; cases i <;> simp [V]
  have d : G.Nodup := slice_unique a _ _
  have g : G.length ≤ 2 := subset_length b d
  change G.length%2 = 0 at e
  by_cases z : G.length = 0
  · have u := List.eq_nil_of_length_eq_zero z
    refine ⟨0,z,?_⟩
    change prod G direction = _
    rw [u,prod_nil,Rat.pow_zero]
  have p := perm_of_len d b (show G.length = 2 by omega)
  refine ⟨1,p.length_eq,?_⟩
  rw [prod_perm p]
  simp [V,direction,pm,prod_cons,prod_nil]

theorem count_copies (a : T.Nodup) (V : List (Side α))
    (e : ∀ w ∈ V, (slice T Prod.snd w).length%2 = 0) :
    let U := V.flatMap (slice T Prod.snd)
    ∃ k, U.length = 2*k ∧ prod U direction = (-1)^k := by
  induction V with
  | nil => exact ⟨0,rfl,(Rat.pow_zero _).symm⟩
  | cons w V ih =>
    obtain ⟨k,ek,gk⟩ := two_copies a (e w (by simp))
    obtain ⟨l,el,gl⟩ := ih (fun v hv => e v (List.mem_cons_of_mem _ hv))
    refine ⟨k+l,?_,?_⟩
    · rw [List.flatMap_cons,List.length_append,ek,el]; omega
    rw [List.flatMap_cons,prod_append,gk,gl,neg_pow,neg_pow,neg_pow]; grind

theorem Selection.pairs_mod_four (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (o : I.length%4 = 3) (l : 12 ≤ I.length) (t : T.length ≤ 10) (neg : s = -1 → T.length ≤ 7) :
    T.length%4 = 0 := by
  let V := pairs (extend I) I
  have g : V.Nodup := pairs_nodup (extend_unique d) d
  have p := parts_perm g a.uniq (f := Prod.snd) (fun v hv => mem_pairs.mpr (a.inside v hv))
  obtain ⟨k,b,c⟩ := count_copies a.uniq V (by
    rintro ⟨x,j⟩ hw
    obtain ⟨hx,hj⟩ := mem_pairs.mp hw
    rw [inside_slice]
    exact a.paired h d o l t neg hx hj)
  rw [prod_perm p,a.orientation h d o,neg_pow] at c
  rw [p.length_eq] at b
  split at c
  · omega
  · contradiction

end FJ.MaxDet.Design
