import FJ.Combinatorics.MaximalDeterminants.HadamardSum

/-!
Regular tournaments of every odd order, for distributing a short sum
over two sets of directions. We also keep an auxiliary signing of sum one.
-/

namespace FJ.MaxDet

variable {α : Type}

theorem total_minus (I : List α) (f : α → Rat) :
    total I (fun i => -f i) = -total I f := by
  induction I <;> simp only [total_cons,total_nil, *] <;> grind

structure Tournament (K : List α) (C : Matrix α α) : Prop where
  skew : ∀ i ∈ K, ∀ j ∈ K, C i j = -C j i
  off : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Sign (C i j)
  null : ∀ i ∈ K, total K (C i) = 0

theorem Tournament.column {K : List α} {C : Matrix α α} (g : Tournament K C)
    (j : α) (hj : j ∈ K) : total K (fun i => C i j) = 0 := by
  rw [total_congr (fun i hi => g.skew i hi j hj),total_minus,g.null j hj]; decide

theorem tournament_exists (K : List α) (d : K.Nodup) (o : K.length%2 = 1) :
    ∃ C : Matrix α α, Tournament K C ∧ ∃ x : α → Rat, (∀ i ∈ K, Sign (x i)) ∧ total K x = 1 := by
  classical
  match K with
  | [] => contradiction
  | [i] =>
    refine ⟨fun _ _ => 0,⟨?_,?_,?_⟩,fun _ => 1,fun _ _ => .inl rfl,?_⟩ <;> simp
  | a::b::K =>
    obtain ⟨ha,e⟩ := List.nodup_cons.mp d
    obtain ⟨hb,f⟩ := List.nodup_cons.mp e
    have ab : a ≠ b := by grind
    obtain ⟨C,g,x,s,t⟩ := tournament_exists K f (by simp only [List.length_cons] at o; omega)
    let y := fun i => if i = a then 1 else if i = b then -1 else x i
    let T := fun i j =>
      if i = a then (if j = a then 0 else if j = b then -1 else x j)
      else if i = b then (if j = a then 1 else if j = b then 0 else -x j)
      else if j = a then -x i else if j = b then x i else C i j
    have u (i : α) (hi : i ∈ K) : i ≠ a ∧ i ≠ b := by grind
    refine ⟨T,⟨?_,?_,?_⟩,y,?_,?_⟩
    · intro i hi j hj
      have z := g.skew
      unfold T; grind
    · intro i hi j hj n
      have z := g.off
      unfold T Sign; unfold Sign at s z; grind
    · intro i hi
      rw [total_cons,total_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [total_congr (l := K) (g := x) (fun j hj => by
          simp [T,(u j hj).1,(u j hj).2]),t]
        simp only [T]; grind
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [total_congr (l := K) (g := fun j => -x j) (fun j hj => by
          simp [T,(u j hj).1,(u j hj).2,Ne.symm ab]),total_minus,t]
        simp only [T]; grind
      rw [total_congr (l := K) (g := C i) (fun j hj => by
        simp [T,(u i hi).1,(u i hi).2,(u j hj).1,(u j hj).2]),g.null i hi]
      obtain ⟨v,w⟩ := u i hi
      simp only [T]; grind
    · intro i hi; unfold y Sign; unfold Sign at s; grind
    · rw [total_cons,total_cons,total_congr (l := K) (g := x) (fun j hj => by
        simp [y,(u j hj).1,(u j hj).2]),t]
      simp only [y]; grind

end FJ.MaxDet
