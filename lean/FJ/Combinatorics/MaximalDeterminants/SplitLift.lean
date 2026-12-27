import FJ.Combinatorics.MaximalDeterminants.Tournament

/-! A complete plane can enlarge the matrix without increasing the
number of Hadamard summands. Consequently the operation can be repeated. -/

namespace FJ.MaxDet

variable {α β γ ι η : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq γ]
  {I : List α} {J : List β} {K : List ι} {P : List γ} {b : Rat}
  {L : ι → Matrix γ γ} {A : ι → Matrix α β}

omit [DecidableEq α] [DecidableEq ι] [DecidableEq γ] in
theorem lineLift_distrib (K : List ι) (L : ι → Matrix γ γ) (M : List η)
    (V : η → ι → Matrix α β) :
    msum M (fun k => lineLift K L (V k)) =
    lineLift K L (fun i => msum M (fun k => V k i)) := by
  funext x y
  simp only [lineLift,msum,tensor,← mul_total]
  exact total_comm M K _

omit [DecidableEq γ] in
theorem diagonal_array (d : K.Nodup) (o : K.length%2 = 1)
    (f : ∀ i ∈ K, Hadamard I J (A i)) :
    ∃ B : ι → ι → Matrix α β, (∀ i ∈ K, ∀ j ∈ K, Hadamard I J (B i j)) ∧
      (∀ i ∈ K, msum K (B i) = A i) ∧ (∀ j ∈ K, msum K (fun i => B i j) = A j) := by
  obtain ⟨C,g,_⟩ := tournament_exists K d o
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil K (by intro h; simp [h] at o)
  let H := A k
  let B := fun i j u v => δ i j*A i u v + C i j * H u v
  refine ⟨B,?_,?_,?_⟩
  · intro i hi j hj
    by_cases h : i = j
    · subst j
      have z := g.skew i hi i hi
      have e : B i i = A i := by funext u v; unfold B; rw [δ_self]; grind
      rw [e]; exact f i hi
    have e : B i j = fun u v => C i j * H u v := by
      funext u v; unfold B; rw [δ_zero h,Rat.zero_mul,Rat.zero_add]
    rw [e]
    exact (f k hk).rows (fun _ _ => g.off i hi j hj h)
  · intro i hi
    funext u v
    unfold B msum
    rw [total_add,total_δ d hi (fun _ => A i u v),total_mul,g.null i hi]; grind
  · intro j hj
    funext u v
    simp only [B,msum,δ_symm (j := j),total_add,total_mul]
    rw [total_δ d hj (fun i => A i u v),g.column j hj]; grind

theorem AffinePlane.retain_sum (h : AffinePlane P K L b) (o : K.length%2 = 1)
    (f : ∀ i ∈ K, Hadamard I J (A i)) :
    HSum (pairs P I) (pairs P J) (lineLift K L A) K.length := by
  obtain ⟨B,g,r,c⟩ := diagonal_array h.indices o f
  let U := fun i => lineLift K L (B i)
  refine ⟨K.map U,List.length_map _,?_,?_⟩
  · intro H hH
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hH
    exact h.lift_hadamard (g i hi) ((r i hi).symm ▸ f i hi)
  intro x _ y _
  rw [msum,total_map]
  change msum K (fun i => lineLift K L (B i)) x y = _
  rw [lineLift_distrib]
  unfold lineLift msum
  apply total_congr
  intro i hi
  exact congrArg (fun V => tensor (L i) V x y) (c i hi)

end FJ.MaxDet
