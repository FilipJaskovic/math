import FJ.Combinatorics.MaximalDeterminants.LineResidues

/-! Exact characterization of integer sums of Hadamards, with explicit cost. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem odd_decomp {x : Rat} (h : ModTwo x 1) :
    ∃ (s : Rat) (z : Int), Sign s ∧ x = s + 4*(z : Rat) := by
  obtain ⟨k,rfl⟩ := h
  by_cases b : k%2 = 0
  · have t : (k : Rat) = 2*((k/2 : Int) : Rat) := by
      have e := congrArg (fun z : Int => (z : Rat)) (show k = 2*(k/2) by omega)
      simpa only [Rat.intCast_mul,Rat.intCast_ofNat] using e
    exact ⟨1,k/2,.inl rfl,by grind⟩
  have t : (k : Rat) = 2*(((k+1)/2 : Int) : Rat)-1 := by
    have e := congrArg (fun z : Int => (z : Rat)) (show k = 2*((k+1)/2)-1 by omega)
    simpa only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_one] using e
  exact ⟨-1,(k+1)/2,.inr rfl,by grind⟩

theorem row_layers (k : α → Nat) (I : List α) :
    (I.map (fun i => 4*((k i+2)/4))).sum ≤ (I.map k).sum + 2*I.length := by
  induction I with
  | nil => simp
  | cons i I ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

variable {I : List α} {J : List β} {A W : Matrix α β}

theorem odd_matrix (h : ∀ i ∈ I, ∀ j ∈ J, ModTwo (W i j) 1) :
    ∃ (S : Matrix α β) (Z : α → β → Int), Signs S I J ∧
        ∀ i ∈ I, ∀ j ∈ J, W i j = S i j + 4*(Z i j : Rat) := by
  classical
  have a : ∀ i j, ∃ t : Rat × Int, i ∈ I → j ∈ J → Sign t.1 ∧ W i j = t.1 + 4*(t.2 : Rat) := by
    intro i j
    by_cases b : i ∈ I ∧ j ∈ J
    · obtain ⟨s,z,e,f⟩ := odd_decomp (h i b.1 j b.2)
      exact ⟨(s,z),fun _ _ => ⟨e,f⟩⟩
    exact ⟨(0,0),fun hi hj => False.elim (b ⟨hi,hj⟩)⟩
  exact ⟨fun i j => (a i j).choose.1,fun i j => (a i j).choose.2,
    fun i hi j hj => ((a i j).choose_spec hi hj).1,fun i hi j hj => ((a i j).choose_spec hi hj).2⟩

theorem layer_bound {u w s : Rat} {k : Nat} {z : Int} (a : -(k : Rat) ≤ w ∧ w ≤ k)
    (b : -1 ≤ u ∧ u ≤ 1) (c : Sign s) (e : w-u = s+4*(z : Rat)) :
    Within ((k+2)/4) z := by
  have t : -((k : Int)+2) ≤ 4*z := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_mul]
    simp only [Rat.intCast_ofNat]; unfold Sign at c; grind
  have r : 4*z ≤ (k : Int)+2 := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_mul]
    simp only [Rat.intCast_ofNat]; unfold Sign at c; grind
  unfold Within; omega

variable [DecidableEq α] [DecidableEq β]

theorem signed_offset (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (n : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0)
    (c : Compatible I J W) :
    ∃ (B : Matrix α β) (k : Nat), HSum I J B k ∧ k ≤ 1 ∧
      (∀ i ∈ I, ∀ j ∈ J, -1 ≤ B i j ∧ B i j ≤ 1 ∧ ModTwo (W i j - B i j) 1) ∧
      SameLines I J (fun i j => W i j - B i j) ∧
      SameLines J I (fun j i => W i j - B i j) := by
  obtain ⟨⟨u,b,t⟩,x,y⟩ := c
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
  · have g := h.transposed d e l (by omega)
    refine ⟨A,1,h.singleton,by decide,?_,x.sub (h.1.uniform_iff.mp (h.uniform m)),
      y.sub (g.1.uniform_iff.mp (g.uniform (by omega)))⟩
    intro i hi j hj
    obtain ⟨z,r⟩ := t i hi j hj
    have f := h.1 i hi j hj
    simp at r
    rcases f with f|f
    · refine ⟨by grind,by grind,z-1,?_⟩
      rw [Rat.intCast_sub,Rat.intCast_one]; grind
    exact ⟨by grind,by grind,z,by grind⟩
  · have a : SameLines I J (fun _ _ => 0) := fun _ _ _ _ => .refl _
    have a' : SameLines J I (fun _ _ => 0) := fun _ _ _ _ => .refl _
    refine ⟨_,0,HSum.zero I J,by decide,?_,x.sub a,y.sub a'⟩
    intro i hi j hj
    obtain ⟨z,r⟩ := t i hi j hj
    refine ⟨by grind,by grind,z,?_⟩
    simp at r; grind

theorem additive_integer (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (n : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0)
    (c : Compatible I J W) (k : α → Nat)
    (b : ∀ i ∈ I, ∀ j ∈ J, -(k i : Rat) ≤ W i j ∧ W i j ≤ k i) :
    ∃ r, r+2 ≤ 8*I.length + (I.map k).sum ∧ HSum I J W r := by
  obtain ⟨B,r,q,a,u,v,w⟩ := signed_offset h d e n l m c
  obtain ⟨S,Z,g,p⟩ := odd_matrix (W := fun i j => W i j-B i j) (fun i hi j hj => (u i hi j hj).2.2)
  have f := additive_sign h d e n l m g
    (g.uniform_iff.mpr (v.congr fun i hi j hj => ⟨Z i j,p i hi j hj⟩))
    (g.transposed.uniform_iff.mpr (w.congr fun j hj i hi => ⟨Z i j,p i hi j hj⟩))
  let C := fun i l j => δ i l * (4*(Z i j : Rat))
  have z : ∀ i ∈ I, HSum I J (C i) (4*((k i+2)/4)) := by
    intro i hi
    apply whole_row h hi
    intro j hj
    exact layer_bound (b i hi j hj) ⟨(u i hi j hj).1,(u i hi j hj).2.1⟩ (g i hi j hj) (p i hi j hj)
  have t := HSum.sum (c := fun i => 4*((k i+2)/4)) z
  refine ⟨_,?_,(q.add f).plus t ?_⟩
  · have := row_layers k I; omega
  intro i hi j hj
  have y : msum I C i j = 4*(Z i j : Rat) := by
    rw [msum,total_congr (g := fun a => δ i a * (4*(Z a j : Rat))) (fun a _ => by
      unfold C; rw [δ_symm]),total_δ d hi (fun a => 4*(Z a j : Rat))]
  rw [y]
  have := p i hi j hj; grind

theorem additive_iff (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (n : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0) (k : α → Nat)
    (b : ∀ i ∈ I, ∀ j ∈ J, -(k i : Rat) ≤ W i j ∧ W i j ≤ k i) :
    (∃ r, HSum I J W r) ↔ Compatible I J W :=
  ⟨fun ⟨_,t⟩ => t.compatible d e n l m,fun c => by
    obtain ⟨r,_,t⟩ := additive_integer h d e n l m c k b; exact ⟨r,t⟩⟩

end FJ.MaxDet
