import FJ.Combinatorics.MaximalDeterminants.Erasure

/-! Uniform sampling without replacement, by successive deletion. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem total_min {I : List α} (h : 0 < I.length) (f : α → Rat) :
    ∃ i ∈ I, ∀ j ∈ I, f i ≤ f j := by
  induction I with
  | nil => simp at h
  | cons i l ih =>
    by_cases b : l = []
    · exact ⟨i,by simp,by simp [b]⟩
    obtain ⟨k,hk,p⟩ := ih (by cases l <;> simp_all)
    rcases (Rat.le_total : f i ≤ f k ∨ f k ≤ f i) with t|t
    · exact ⟨i,by simp,fun j hj => by
        rcases List.mem_cons.mp hj with rfl|a
        · exact Rat.le_refl
        exact Rat.le_trans t (p j a)⟩
    · exact ⟨k,by simp [hk],fun j hj => by
        rcases List.mem_cons.mp hj with rfl|a
        · exact t
        exact p j a⟩

theorem min_average {I : List α} (h : 0 < I.length) (f : α → Rat) :
    ∃ i ∈ I, f i ≤ (I.length : Rat)⁻¹ * total I f := by
  obtain ⟨i,hi,e⟩ := total_min h f
  have t := total_mono (l := I) (f := fun _ => f i) e
  rw [total_const] at t
  have a := Rat.natCast_pos.mpr h
  refine ⟨i,hi,Rat.le_of_mul_le_mul_left ?_ a⟩
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt a),Rat.one_mul]
  exact t

theorem subset_length {l t : List α} (h : l ⊆ t) (d : l.Nodup) : l.length ≤ t.length := by
  have e := total_subset d h (f := fun _ => 1) (by intros; decide)
  simpa only [total_const,Rat.mul_one,Rat.natCast_le_natCast] using e

theorem subset_total [DecidableEq α] {I K : List α} (d : I.Nodup) (e : K.Nodup)
    (sub : K ⊆ I) (f : α → Rat) :
    total I (fun i => if i ∈ K then f i else 0) = total K f := by
  let L := I.filter (fun k => decide (k ∉ K))
  have p : I.Perm (K ++ L) := by
    have dn : (K ++ L).Nodup := by
      exact List.nodup_append.mpr ⟨e,d.filter _,by simp [L]; grind⟩
    have a : K ++ L ⊆ I := by
      intro i hi
      rcases List.mem_append.mp hi with h|h
      · exact sub h
      · exact (List.mem_filter.mp h).1
    have b : I ⊆ K ++ L := by
      intro i hi; simp [L,hi]; grind
    exact perm_of_len d b (Nat.le_antisymm (subset_length b d) (subset_length a dn))
  rw [total_perm p,total_append,total_congr (l := K) (g := f) (fun i hi => if_pos hi),
    total_congr (l := L) (g := fun _ => 0) (fun i hi => if_neg (by simpa using (List.mem_filter.mp hi).2))]
  simp [Rat.add_zero]

def prob (t : Nat) : Nat → Nat → Rat
  | _, 0 => 1
  | m, k+1 => (m : Rat)⁻¹ * ((m-t : Nat) : Rat) * prob t (m-1) k

theorem prob_nonneg (t n k : Nat) (h : k ≤ n) : 0 ≤ prob t n k := by
  induction k generalizing n with
  | zero => rw [prob]; decide
  | succ k ih =>
    have p := Rat.natCast_pos.mpr (show 0 < n by omega)
    rw [prob]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p)) Rat.natCast_nonneg)
      (ih _ (by omega))

theorem prob_mono {a b n k : Nat} (ab : a ≤ b) (h : k ≤ n) :
    prob b n k ≤ prob a n k := by
  induction k generalizing n with
  | zero => rw [prob,prob]; exact Rat.le_refl
  | succ k ih =>
    have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < n by omega)))
    rw [prob,prob]
    exact mul_mono (Rat.mul_nonneg p Rat.natCast_nonneg) (prob_nonneg _ _ _ (by omega))
      (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (by omega)) p) (ih (by omega))

theorem prob_two {n k : Nat} (h : k ≤ n) :
    prob 2 n k * ((n : Rat)*n) ≤ ((n-k : Nat) : Rat)*((n-k : Nat) : Rat) := by
  induction k generalizing n with
  | zero => simp [prob]
  | succ k ih =>
    have pos := Rat.natCast_pos.mpr (show 0 < n by omega)
    have nz := Rat.ne_of_gt pos
    have m := ih (n := n-1) (by omega)
    rw [show n-1-k = n-(k+1) by omega] at m
    have a : ((n-2 : Nat) : Rat)*n ≤ ((n-1 : Nat) : Rat)*((n-1 : Nat) : Rat) := by
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => simp
        | succ n =>
          rw [show n+1+1-2 = n by omega,show n+1+1-1 = n+1 by omega]
          simp [Rat.natCast_add]
          rw [show ((n : Rat)+1)*((n : Rat)+1) = ((n : Rat)*((n : Rat)+1+1))+1 by grind]
          grind
    rw [prob,show (n : Rat)⁻¹*((n-2 : Nat) : Rat)*prob 2 (n-1) k*((n : Rat)*n) =
        prob 2 (n-1) k * (((n-2 : Nat) : Rat)*n) by grind]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a (prob_nonneg _ _ _ (by omega))) m

variable [DecidableEq α]

def sample : Nat → List α → (List α → Rat) → Rat
  | 0, I, f => f I
  | k+1, I, f => (I.length : Rat)⁻¹ * total I (fun i => sample k (I.erase i) f)

theorem sample_choice (k : Nat) {I : List α} (d : I.Nodup) (h : k ≤ I.length)
    (f : List α → Rat) :
    ∃ K ⊆ I, K.Nodup ∧ K.length = I.length-k ∧ f K ≤ sample k I f := by
  induction k generalizing I with
  | zero => exact ⟨I,List.Subset.refl _,d,rfl,Rat.le_refl⟩
  | succ k ih =>
    obtain ⟨i,hi,t⟩ := min_average (I := I) (by omega) (fun i => sample k (I.erase i) f)
    have e := List.length_erase_of_mem hi
    obtain ⟨K,s,b,r,u⟩ := ih (d.erase i) (by omega)
    exact ⟨K,s.trans List.erase_subset,b,by omega,Rat.le_trans u t⟩

theorem sample_congr (k : Nat) (I : List α) {f g : List α → Rat}
    (h : ∀ L ⊆ I, f L = g L) : sample k I f = sample k I g := by
  induction k generalizing I with
  | zero => exact h I (List.Subset.refl _)
  | succ k ih =>
    rw [sample,sample]
    exact congrArg ((I.length : Rat)⁻¹ * ·) (total_congr fun i _ =>
      ih (I.erase i) fun l hl => h l (hl.trans List.erase_subset))

theorem sample_total (k : Nat) (I : List α) (J : List β) (f : List α → β → Rat) :
    sample k I (fun L => total J (f L)) = total J (fun j => sample k I (fun L => f L j)) := by
  induction k generalizing I with
  | zero => rfl
  | succ k ih =>
    simp only [sample,ih]
    rw [total_comm I J (fun i j => sample k (I.erase i) (fun L => f L j)),mul_total]

theorem sample_mul (k : Nat) (I : List α) (a : Rat) (f : List α → Rat) :
    sample k I (fun L => f L*a) = sample k I f * a := by
  induction k generalizing I with
  | zero => rfl
  | succ k ih => simp only [sample,ih,total_mul,Rat.mul_assoc]

noncomputable def containsAll (S L : List α) : Rat := by
  classical
  exact if S ⊆ L then 1 else 0

theorem contains_all {S L : List α} (h : S ⊆ L) : containsAll S L = 1 := by
  simp [containsAll,h]

theorem contains_not {S L : List α} (h : ¬ S ⊆ L) : containsAll S L = 0 := by
  simp [containsAll,h]

theorem sample_contains (k : Nat) {I S : List α} (d : I.Nodup) (e : S.Nodup)
    (h : k ≤ I.length) :
    sample k I (containsAll S) = prob S.length I.length k * containsAll S I := by
  induction k generalizing I with
  | zero => simp [sample,prob]
  | succ k ih =>
    rw [sample,prob]
    have eq (i : α) (hi : i ∈ I) : sample k (I.erase i) (containsAll S) =
        prob S.length (I.length-1) k * containsAll S (I.erase i) := by
      have a := List.length_erase_of_mem hi
      rw [ih (d.erase i) (by omega),a]
    rw [total_congr eq,mul_total]
    by_cases s : S ⊆ I
    · have a : ∀ i ∈ I, containsAll S (I.erase i) = 1 - (if i ∈ S then 1 else 0) := by
        intro i _
        by_cases b : i ∈ S
        · rw [contains_not (fun z => d.not_mem_erase (z b)),if_pos b]; grind
        · rw [contains_all (fun j hj => d.mem_erase_iff.mpr ⟨by grind,s hj⟩),if_neg b]; grind
      rw [total_congr a,total_sub,subset_total d e s (fun _ => 1),total_const,total_const,
        contains_all s]
      have g := subset_length s e
      have ed : ((I.length-S.length : Nat) : Rat) + S.length = I.length := by
        rw [← Rat.natCast_add,Nat.sub_add_cancel g]
      grind
    · rw [contains_not s,total_congr (g := fun _ => 0)
          (fun i _ => contains_not (fun z => s (z.trans List.erase_subset)))]
      simp

end FJ.MaxDet
