import FJ.Combinatorics.MaximalDeterminants.AdmissibleCuts

/-! Elementary operations on whole-line selections. -/

namespace FJ.MaxDet

variable {α β : Type} {I E K : List α} {J : List β} {A : Matrix α β}
  {n t : Nat} {s z : Rat}

theorem Cut.concat (h : Cut A I J E n s) (g : Cut A I J K t z)
    (f : ∀ i ∈ K, i ∉ E) :
    Cut A I J (E++K) (n+t) (s*z) := by
  obtain ⟨e,a,rfl,u⟩ := h
  obtain ⟨b,c,rfl,v⟩ := g
  refine ⟨List.nodup_append.mpr ⟨e,b,by grind⟩,?_,List.length_append,?_⟩
  · intro _ hi; exact (List.mem_append.mp hi).elim (@a _) (@c _)
  intro j hj; rw [prod_append,u _ hj,v _ hj]

theorem Cut.switch [DecidableEq α] (h : Cut A I J E n s) {a b c d : α}
    (m : a ∈ E) (x : b ∈ I) (y : c ∈ I) (w : d ∈ I)
    (u : b ∉ E) (v : c ∉ E) (q : d ∉ E)
    (l : b ≠ c) (k : b ≠ d) (r : c ≠ d)
    (p : ∀ j ∈ J, A a j = A b j*(A c j*A d j)) :
    Cut A I J (b::c::d::E.erase a) (n+2) s := by
  obtain ⟨e,f,rfl,g⟩ := h
  have t := List.perm_cons_erase m
  have i := (List.nodup_cons.mp (t.nodup e)).2
  have len := List.length_erase_of_mem m
  have nonempty := List.length_pos_of_mem m
  have sub : E.erase a ⊆ E := List.erase_subset
  refine ⟨?_,?_,by simp only [List.length_cons]; omega,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,i]
    have m1 : b ∉ E.erase a := fun h => u (sub h)
    have m2 : c ∉ E.erase a := fun h => v (sub h)
    have m3 : d ∉ E.erase a := fun h => q (sub h)
    grind
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact x
    rcases List.mem_cons.mp hj with rfl | hj
    · exact y
    rcases List.mem_cons.mp hj with rfl | hj
    · exact w
    exact f (sub hj)
  intro j hj
  have b := g j hj
  rw [prod_perm t,prod_cons,p j hj] at b
  simp only [prod_cons]; grind

def Grow (A : Matrix α β) (I : List α) (J : List β) (n cap : Nat) (s : Rat) :=
  ∃ E, Cut A I J E n s ∧ Quads A I J E cap

theorem Grow.trim {c t : Nat} (h : Grow A I J n c s) (p : t ≤ c) : Grow A I J n t s := by
  obtain ⟨E,z,g⟩ := h
  exact ⟨E,z,fun k hk => g k (Nat.le_trans hk p)⟩

theorem Grow.plus {cap : Nat} (h : Grow A I J n cap s) (t : Nat) (l : t ≤ cap) :
    ∃ E, Cut A I J E (n+4*t) s := by
  obtain ⟨E,e,u⟩ := h
  obtain ⟨K,b,c⟩ := u t l
  exact ⟨_,e.add b c⟩

theorem other_sizes [DecidableEq α] {cap : Nat}
    (d : I.Nodup) (h : Grow A I J 11 cap (-1)) (g : Grow A I J 14 cap 1)
    (f : ∀ j ∈ J, prod I (fun i => A i j) = -1)
    (l : I.length%4 = 1) (p : I.length ≤ 8*cap+1)
    (n : Nat) (r : 9 ≤ n) (u : n ≤ I.length) (v : n%4 = 3)
    (a : I.length-n ≠ 2) (b : I.length-n ≠ 6) (c : I.length-n ≠ 10) :
    ∃ K, Cut A I J K n (-1) := by
  by_cases z : n ≤ 4*cap+11
  · rw [show n = 11+4*((n-11)/4) by omega]
    exact h.plus _ (by omega)
  obtain ⟨K,w⟩ := g.plus ((I.length-n-14)/4) (by omega)
  rw [show n = I.length-(14+4*((I.length-n-14)/4)) by omega]
  exact ⟨_,w.complement d f⟩

end FJ.MaxDet
