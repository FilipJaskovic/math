import FJ.Combinatorics.MaximalDeterminants.EnergyBlocks

/-! Exact Gram energy after zeroing an arbitrary rectangular corner. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {I K : List α} {L J : List β} {A : Matrix α β}
  {i j : α} {s : Rat}

def cornerError (J : List β) (A : Matrix α β) (K : List α) (L : List β) (v : Rat) :=
  fun i j => gram J (eraseCorner A K L) i j - (v-L.length)*δ i j -
    (if i ∈ K ∨ j ∈ K then 0 else 1)

theorem corner_symmetric (J : List β) (A : Matrix α β) (K : List α) (L : List β) (v : Rat) :
    Symmetric (cornerError J A K L v) := by
  intro i j
  rw [cornerError,cornerError,δ_symm,gram_symm]; grind

theorem erased_row (e : J.Nodup) (f : L.Nodup) (u : L ⊆ J) (hi : i ∈ K) (j : α) :
    gram J (eraseCorner A K L) i j = gram J A i j - gram L A i j := by
  rw [gram_at,dot,gram_at,gram_at,dot,dot,← subset_total e f u,← total_sub]
  apply total_congr
  intro b _
  unfold eraseCorner
  grind

theorem untouched (h : RankOneGram I J A (I.length-1)) (hi : i ∈ rest I K) (hj : j ∈ rest I K) :
    cornerError J A K L I.length i j = diag (fun _ => (L.length : Rat)-1) i j := by
  obtain ⟨ri,ni⟩ := mem_rest.mp hi
  obtain ⟨rj,nj⟩ := mem_rest.mp hj
  have b : gram J (eraseCorner A K L) i j = gram J A i j := by
    rw [gram_at,gram_at]; apply dot_congr <;> intros <;> unfold eraseCorner <;> grind
  rw [cornerError,b,h i ri j rj,if_neg (by grind),diag]
  grind

theorem corner_strip (h : RankOneGram I J A (I.length-1))
    (e : J.Nodup) (f : L.Nodup) (u : L ⊆ J) (rk : K ⊆ I) (hi : i ∈ K) (hj : j ∈ I) :
    cornerError J A K L I.length i j = stripError A L i j := by
  rw [cornerError,erased_row e f u hi,h i (rk hi) j hj,if_pos (.inl hi),stripError]
  grind

theorem corner_gram (h : RankOneGram I J A (I.length-1))
    (q : RankOneGram J I (transpose A) (I.length-1))
    (m : ∀ j ∈ J, colSum I A j = s) (p : s*s = 2*I.length-1)
    (g : Signs A I J) (d : I.Nodup) (e : J.Nodup) (dk : K.Nodup) (dl : L.Nodup)
    (rk : K ⊆ I) (cl : L ⊆ J) :
    let a := (L.length : Rat)-1
    let c := fun i => s-total L (A i)
    energy I I (cornerError J A K L I.length) =
      (I.length-(K.length : Rat))*(a*a) +
      2*((K.length : Rat)*a*(I.length-L.length)+dot K c c) - energy K K (stripError A L) := by
  let G := cornerError J A K L I.length
  have x : energy K I G = energy K I (stripError A L) :=
    energy_congr fun _ hi _ hj => corner_strip h e dl cl rk hi hj
  have y : energy K K G = energy K K (stripError A L) :=
    energy_congr fun _ hi _ hj => corner_strip h e dl cl rk hi (rk hj)
  have z : energy (rest I K) (rest I K) G =
      energy (rest I K) (rest I K) (diag (fun _ => (L.length : Rat)-1)) :=
    energy_congr fun _ hi _ hj => untouched h hi hj
  have w : (I.length : Rat) = K.length + ((rest I K).length : Rat) := by
    rw [← Rat.natCast_add,rest_length d dk rk]
  have r := (corner_symmetric J A K L I.length).energy_blocks (rest_perm d dk rk)
  rw [z,x,y,energy_diag (I := rest I K) (d.filter _)] at r
  have t : energy K I (stripError A L) =
      total K (fun i => (s-total L (A i))*(s-total L (A i)) +
        ((L.length : Rat)-1)*(I.length-L.length)) :=
    total_congr fun _ hi => strip_norm q m p g d dl cl (rk hi)
  rw [t,total_add,total_const] at r
  dsimp only [dot]
  rw [r,w]; grind

end FJ.MaxDet
