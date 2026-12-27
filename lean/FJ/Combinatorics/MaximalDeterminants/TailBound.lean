import FJ.Combinatorics.MaximalDeterminants.BandFamily

/-! A determinant bound retaining a principal block exactly. The other
rows may first be sheared by arbitrary combinations of that block. -/

namespace FJ.MaxDet

variable {α β : Type} {I K T : List α} {J : List β} {H : Matrix α β}
  {A : Matrix α α}

theorem PD.tail_bound (p : PD A (T++K)) (s : Symmetric A) :
    det A (T++K) ≤ det A T * prod K (fun i => A i i) := by
  induction T generalizing A with
  | nil => simpa [det,Rat.one_mul] using p.hadamard s
  | cons i T ih =>
    rw [List.cons_append,pd_cons] at p
    have q := p.1
    have u := p.2
    have t := ih u (s.schur i)
    have h := u.perm (s.schur i) List.perm_append_comm
    have v := prod_bound (I := K) (fun _ hk => h.append_left.diagonal (s.schur i) hk)
      (fun j _ => schur_decrease A s i q j)
    have e := Rat.le_trans t (Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt u.append_left.det_pos))
    rw [List.cons_append,det,det,pivot _ _ _ _ _ (Rat.ne_of_gt q),pivot _ _ _ _ _ (Rat.ne_of_gt q),
      Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt q)

def shiftRows [DecidableEq α] (T : List α) (H : Matrix α β) (C : Matrix α α) :=
  fun i j => if i ∈ T then H i j else H i j-mm T C H i j

variable [DecidableEq α]

theorem det_shift (d : (T++K).Nodup) (H : Matrix α β) (C : Matrix α α) (J : List β) :
    minor (shiftRows T H C) (T++K) J = minor H (T++K) J := by
  have t : T.map (shiftRows T H C) = T.map H :=
    List.map_congr_left fun _ hi => funext fun _ => if_pos hi
  have u : K.map (shiftRows T H C) = K.map (fun i j => H i j - mm T C H i j) :=
    List.map_congr_left fun i hi => funext fun _ => if_neg
      (fun h => (List.nodup_append.mp d).2.2 i h i hi rfl)
  unfold minor
  rw [List.map_append,t,u,List.map_append]
  exact shear_many _ T H (fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩) K H C J

theorem normalized_shift (d : (T++K).Nodup) (e : J.Nodup)
    (len : (T++K).length = J.length) (H : Matrix α β) (C : Matrix α α) :
    det (normalizedGram J (shiftRows T H C)) (T++K) = det (normalizedGram J H) (T++K) := by
  rw [normalized_det e len,det_shift d,normalized_det e len]

theorem shift_prefix (T : List α) (H : Matrix α β) (C : Matrix α α) (J : List β) :
    det (normalizedGram J (shiftRows T H C)) T = det (normalizedGram J H) T := by
  apply minor_congr
  intro i hi k hk
  unfold normalizedGram
  rw [gram_at,gram_at,show shiftRows T H C i = H i from funext fun _ => if_pos hi,
    show shiftRows T H C k = H k from funext fun _ => if_pos hk]

theorem shift_bound (d : I.Nodup) (e : J.Nodup) (p : 0 < J.length)
    (len : I.length = J.length) (u : (K++T).Perm I)
    (z : det (normalizedGram J H) I ≠ 0) (C : Matrix α α) {f : α → Rat}
    (b : ∀ i ∈ K, normalizedGram J (shiftRows T H C) i i ≤ f i) :
    det (normalizedGram J H) I ≤ det (normalizedGram J H) T * prod K f := by
  have q : (T++K).Perm I := List.perm_append_comm.trans u
  have r : det (normalizedGram J (shiftRows T H C)) (T++K) = det (normalizedGram J H) I := by
    rw [normalized_shift (q.symm.nodup d) e (q.length_eq.trans len),simultaneous_perm q]
  have v := normalized_pd p (show det (normalizedGram J (shiftRows T H C)) (T++K) ≠ 0 by rwa [r])
  have s := normalized_symm J (shiftRows T H C)
  have w := v.tail_bound s
  rw [← r,← shift_prefix T H C J]
  refine Rat.le_trans w (Rat.mul_le_mul_of_nonneg_left (prod_bound ?_ b)
    (Rat.le_of_lt v.append_left.det_pos))
  exact fun _ hi => v.diagonal s (List.mem_append_right _ hi)

end FJ.MaxDet
