import FJ.Combinatorics.MaximalDeterminants.Determinant

/-!
Multiplicativity, pivoting, rectangular Gram matrices.
No hypothesis on the pivot order is built
into the determinant.
-/

namespace FJ.MaxDet

variable {α β γ : Type}

def mm (K : List γ) (A : Matrix α γ) (B : Matrix γ β) : Matrix α β :=
  fun i j => total K (fun k => A i k * B k j)

def dot (J : List β) (f g : β → Rat) := total J (fun i => f i * g i)
def gram (J : List β) (A : Matrix α β) := mm J A (transpose A)

theorem gram_at (J : List β) (A : Matrix α β) (i j : α) : gram J A i j = dot J (A i) (A j) := rfl
theorem dot_comm (J : List β) (f g : β → Rat) : dot J f g = dot J g f := by
  apply total_congr; intro i _; exact Rat.mul_comm _ _

theorem dot_nonneg (J : List β) (f : β → Rat) : 0 ≤ dot J f f :=
  total_nonneg fun _ _ => sq_nonneg _

theorem dot_zero {J : List β} {f : β → Rat} (h : dot J f f = 0) : ∀ i ∈ J, f i = 0 := by
  intro i hi
  have t := (total_zero_iff (l := J) (f := fun x => f x * f x)
    (fun _ _ => sq_nonneg _)).mp h i hi
  exact (Rat.mul_eq_zero.mp t).elim id id

theorem dot_linear (J : List β) (f g u : β → Rat) (a b : Rat) :
    dot J (fun i => a * f i + b * g i) u = a * dot J f u + b * dot J g u := by
  simp only [dot, Rat.add_mul, Rat.mul_assoc, total_add, mul_total]

theorem gram_symm (J : List β) (A : Matrix α β) (i j : α) : gram J A i j = gram J A j i :=
  dot_comm J (A i) (A j)

theorem mm_assoc (K : List γ) (J : List β) (A : Matrix α γ) (B : Matrix γ β)
    {η : Type} (C : Matrix β η) : mm J (mm K A B) C = mm K A (mm J B C) := by
  funext i j
  simp only [mm, ← total_mul, ← mul_total, Rat.mul_assoc]
  exact total_comm J K _

/-- Two alternating multilinear expressions agree on the coordinate vectors,
hence on all inputs. Here the two expressions are the sides of Binet's identity. -/
private theorem volume_congr_row (P U : List (γ → Rat)) (f g : γ → Rat)
    (K : List γ) (h : ∀ i ∈ K, f i = g i) :
    volume (P ++ f::U) K = volume (P ++ g::U) K := by
  induction P generalizing K with
  | nil => exact lap_congr h (by intros; rfl)
  | cons r P ih =>
    simp only [List.cons_append,volume_cons]
    exact lap_congr (by intros; rfl) (fun u hu => ih u (fun i hi => h i (hu hi)))

private theorem interpolate [DecidableEq γ] (K : List γ) (d : K.Nodup)
    (B : Matrix γ β) (J : List β) (P : List γ) (U : List (γ → Rat))
    (sub : P ⊆ K) (len : P.length + U.length = K.length) :
    volume (P.map B ++ U.map (fun x j => total K (fun k => x k * B k j))) J =
      volume (P.map δ ++ U) K * minor B K J := by
  induction U generalizing P with
  | nil =>
    simp only [List.map_nil,List.append_nil]
    change minor B P J = minor δ P K * minor B K J
    by_cases h : P.Nodup
    · obtain ⟨_,_,e⟩ := row_perm (perm_of_len h sub (by simpa using len))
      rw [e B J,e δ K,show minor δ K K = 1 from det_id d,Rat.mul_one]
    · rw [minor_duplicate B h,minor_duplicate δ h, Rat.zero_mul]
  | cons x U ih =>
    rw [List.map_cons, volume_sum]
    have expandX : volume (P.map δ ++ x :: U) K =
        total K (fun k => x k * volume (P.map δ ++ δ k :: U) K) := by
      rw [← volume_sum]
      have ex : ∀ i ∈ K, x i = total K (fun k => x k * δ k i) := by
        intro i hi
        symm
        exact (total_congr (l := K) (g := fun j => δ i j * x j)
          (fun j _ => by rw [δ_symm]; grind)).trans (total_δ d hi x)
      apply volume_congr_row _ _ _ _ _ ex
    rw [expandX,← total_mul]
    apply total_congr
    intro k hk
    have e := ih (P ++ [k]) (by grind) (by simp at len ⊢; omega)
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] at e
    rw [e,Rat.mul_assoc]

theorem minor_mm (K : List γ) (d : K.Nodup) (A : Matrix α γ) (B : Matrix γ β)
    (I : List α) (J : List β) (len : I.length = K.length) :
    minor (mm K A B) I J = minor A I K * minor B K J := by
  classical
  have e := interpolate K d B J [] (I.map A) (by simp) (by simp [len])
  simpa only [List.map_nil, List.nil_append, List.map_map, Function.comp_def, minor] using! e

theorem det_mm {I : List α} (d : I.Nodup) (A B : Matrix α α) :
    det (mm I A B) I = det A I * det B I := minor_mm I d A B I I rfl

theorem gram_det {J : List β} (d : J.Nodup) (A : Matrix α β) (I : List α)
    (len : I.length = J.length) :
    det (gram J A) I = minor A I J * minor A I J := by
  unfold det gram
  rw [minor_mm J d _ _ _ _ len,minor_transpose]

theorem volume_repeated (P Q : List (β → Rat)) (f : β → Rat) (h : f ∈ P) (J : List β) :
    volume (P ++ f :: Q) J = 0 := by
  have d : ¬ (P ++ f :: Q).Nodup := by
    intro he
    exact (List.nodup_append.mp he).2.2 f h f (by simp) rfl
  simpa [minor] using minor_duplicate (fun a : β → Rat => a) d J

/-- Add multiples of a row in the prefix to any set of subsequent rows. -/
theorem shear (P : List (β → Rat)) (f : β → Rat) (h : f ∈ P)
    (I : List α) (A : Matrix α β) (t : α → Rat) (J : List β) :
    volume (P ++ I.map (fun i j => A i j + t i * f j)) J = volume (P ++ I.map A) J := by
  induction I generalizing P with
  | nil => rfl
  | cons i I ih =>
    have e := volume_linear P (I.map (fun k j => A k j + t k * f j)) (A i) f 1 (t i) J
    rw [volume_repeated P _ f h] at e
    simp only [Rat.one_mul, Rat.mul_zero, Rat.add_zero] at e
    rw [List.map_cons,e,List.map_cons]
    simpa only [List.append_assoc,List.singleton_append] using ih (P ++ [A i]) (by simp [h])

theorem scale_rows (I : List α) (A : Matrix α β) (t : α → Rat) (J : List β) :
    minor (fun i j => t i * A i j) I J = prod I t * minor A I J := by
  induction I generalizing J with
  | nil => simp [minor]
  | cons i I ih =>
    rw [expand,expand,prod_cons,funext ih,lap_smul]
    have h := lap_linear (A i) (A i) (minor A I) (t i) 0 J
    simp only [Rat.zero_mul,Rat.add_zero] at h
    rw [h]; grind

theorem scale_const (I : List α) (A : Matrix α β) (t : Rat) (J : List β) :
    minor (fun i j => t * A i j) I J = t ^ I.length * minor A I J := by
  rw [scale_rows I A (fun _ => t) J,prod_const]

def schur (A : Matrix α β) (i : α) (j : β) : Matrix α β :=
  fun k l => A k l - A k j / A i j * A i l

theorem pivot (A : Matrix α β) (i : α) (j : β) (I : List α) (J : List β)
    (h : A i j ≠ 0) :
    minor A (i::I) (j::J) = A i j * minor (schur A i j) I J := by
  have sh := shear [A i] (A i) (by simp) I A (fun k => -(A k j / A i j)) (j::J)
  simp only [Rat.neg_mul,← Rat.sub_eq_add_neg, List.singleton_append] at sh
  change volume (A i :: I.map (schur A i j)) (j::J) = minor A (i::I) (j::J) at sh
  rw [← sh,volume_cons,lap_cons]
  have z : ∀ K, volume (I.map (schur A i j)) (j::K) = 0 := by
    intro K
    rw [show volume (I.map (schur A i j)) (j::K) = minor (schur A i j) I (j::K) from rfl,
      expand_column]
    apply lap_zero
    intro k _
    simp [schur,Rat.div_mul_cancel h,Rat.sub_self]
  rw [funext z,lap_zero_right]
  change A i j * minor (schur A i j) I J - 0 = _
  grind

end FJ.MaxDet
