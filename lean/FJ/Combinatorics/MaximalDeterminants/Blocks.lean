import FJ.Combinatorics.MaximalDeterminants.RankOne

/-! Block elimination and Sylvester's determinant identity for rectangular factors. -/

namespace FJ.MaxDet

variable {α β γ η : Type}

theorem minor_map (A : Matrix γ η) (f : α → γ) (g : β → η) (I : List α) (J : List β) :
    minor A (I.map f) (J.map g) = minor (fun i j => A (f i) (g j)) I J := by
  rw [← minor_transpose]
  have e : minor (transpose A) (J.map g) (I.map f) =
      minor (transpose (fun i j => A i (g j))) J (I.map f) := by
    simp only [minor,List.map_map]; rfl
  rw [e,minor_transpose]
  simp only [minor,List.map_map]; rfl

theorem det_map (A : Matrix γ γ) (f : α → γ) (I : List α) :
    det A (I.map f) = det (fun i j => A (f i) (f j)) I := minor_map _ _ _ _ _

theorem shear_many (P : List (β → Rat)) (K : List γ) (B : Matrix γ β)
    (h : ∀ k ∈ K, B k ∈ P) (I : List α) (A : Matrix α β) (t : Matrix α γ) (J : List β) :
    volume (P ++ I.map (fun i j => A i j - mm K t B i j)) J = volume (P ++ I.map A) J := by
  induction K with
  | nil => simp only [mm,total_nil,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero]
  | cons k K ih =>
    let U : Matrix α β := fun i j => A i j - mm K t B i j
    have e : (fun i j => A i j - mm (k::K) t B i j) =
        (fun i j => U i j + (-t i k) * B k j) := by
      funext i j
      simp only [U,mm,total_cons]
      grind
    rw [e,shear P (B k) (h k (by simp)) I U (fun i => -t i k) J]
    exact ih fun i hi => h i (by simp [hi])

theorem nodup_map {f : α → β} (inj : ∀ i j, f i = f j → i = j) {l : List α} (d : l.Nodup) :
    (l.map f).Nodup := List.Pairwise.map f (fun i j ne e => ne (inj i j e)) d

variable [DecidableEq α]

theorem det_unit_prefix {I J : List α} (d : (I ++ J).Nodup) (A : Matrix α α)
    (h : ∀ i ∈ I ++ J, ∀ j ∈ I, A i j = δ i j) :
    det A (I ++ J) = det A J := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.cons_append] at h d ⊢
    obtain ⟨hn,t⟩ := List.nodup_cons.mp d
    have e : det A (i::(I ++ J)) = A i i * det A (I ++ J) := by
      apply minor_isolated
      intro k hk
      rw [h k (by simp [hk]) i (by simp)]
      exact δ_zero (by grind)
    rw [e,h i (by simp) i (by simp),δ_self,Rat.one_mul]
    exact ih t (fun k hk j hj => h k (by simp [hk]) j (by simp [hj]))

def residual (I : List α) (A : Matrix α α) : Matrix α α := fun i j => A i j - mm I A A i j

theorem block_unit {I J : List α} (d : (I ++ J).Nodup) (A : Matrix α α)
    (h : ∀ i ∈ I, ∀ j ∈ I, A i j = δ i j) :
    det A (I ++ J) = det (residual I A) J := by
  let M := fun i => if i ∈ I then A i else residual I A i
  obtain ⟨p,_,u⟩ := List.nodup_append.mp d
  have off : ∀ j ∈ J, j ∉ I := fun j hj e => u j e j hj rfl
  have em : I.map M = I.map A := List.map_congr_left fun i hi => if_pos hi
  have en : J.map M = J.map (residual I A) := List.map_congr_left fun j hj => if_neg (off j hj)
  have e : det M (I ++ J) = det A (I ++ J) := by
    simp only [det, minor, List.map_append,em,en]
    exact shear_many (I.map A) I A (fun k hk => List.mem_map.mpr ⟨k,hk,rfl⟩) J A A _
  have g : ∀ i ∈ I ++ J, ∀ j ∈ I, M i j = δ i j := by
    intro i hi j hj
    rcases List.mem_append.mp hi with a|a
    · simp [M,a,h i a j hj]
    · have ne : i ≠ j := by grind
      have m : mm I A A i j = A i j := by
        unfold mm
        rw [total_congr (g := fun k => δ j k * A i k) (fun k hk => by
          rw [h k hk j hj,δ_symm,Rat.mul_comm])]
        exact total_δ p hj _
      simp [M,off i a,residual,m,Rat.sub_self,δ_zero ne]
  rw [← e,det_unit_prefix d M g]
  unfold det minor
  rw [en]

variable [DecidableEq β]

def sylvesterBlock (A : Matrix α β) (B : Matrix β α) : Matrix (α ⊕ β) (α ⊕ β)
  | .inl i, .inl j => δ i j
  | .inl i, .inr j => A i j
  | .inr i, .inl j => -B i j
  | .inr i, .inr j => δ i j

theorem sylvester {I : List α} {J : List β} (d : I.Nodup) (p : J.Nodup)
    (A : Matrix α β) (B : Matrix β α) :
    det (fun i j => δ i j + mm J A B i j) I = det (fun i j => δ i j + mm I B A i j) J := by
  let L : List (α ⊕ β) := I.map .inl
  let R : List (α ⊕ β) := J.map .inr
  let U := sylvesterBlock A B
  have dn : (L ++ R).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map (by simp) d,nodup_map (by simp) p,?_⟩
    simp [L,R]
  have h : ∀ i ∈ L, ∀ j ∈ L, U i j = δ i j := by
    intro i hi j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    simp [U,sylvesterBlock,δ]
  have k : ∀ i ∈ R, ∀ j ∈ R, U i j = δ i j := by
    intro i hi j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
    simp [U,sylvesterBlock,δ]
  have pm : (L ++ R).Perm (R ++ L) := List.perm_append_comm
  have e := simultaneous_perm pm U
  rw [block_unit dn U h,block_unit (pm.nodup dn) U k] at e
  unfold L R at e
  rw [det_map,det_map] at e
  have neg {γ : Type} (T : List γ) (f : γ → Rat) : total T (fun x => -(f x)) = -total T f := by
    induction T <;> simp only [total_nil,total_cons, *] <;> grind
  simp only [residual,mm,U,total_map,sylvesterBlock,Rat.neg_mul,Rat.mul_neg,neg,
    Rat.sub_eq_add_neg,Rat.neg_neg] at e
  exact e.symm

end FJ.MaxDet
