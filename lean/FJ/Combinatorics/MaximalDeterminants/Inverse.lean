import FJ.Combinatorics.MaximalDeterminants.Pairs

/-! Cancellation and determinant updates, proved from multilinearity. -/

namespace FJ.MaxDet

variable {α β γ η : Type}

theorem mm_congr {I : List α} {A A' : Matrix β α} {B B' : Matrix α γ}
    {i : β} {j : γ} (a : ∀ k ∈ I, A i k = A' i k) (b : ∀ k ∈ I, B k j = B' k j) :
    mm I A B i j = mm I A' B' i j :=
  total_congr fun k hk => by rw [a k hk,b k hk]

theorem mm_add_left (I : List α) (A B : Matrix β α) (C : Matrix α γ) :
    mm I (fun i j => A i j + B i j) C = fun i j => mm I A C i j + mm I B C i j := by
  funext i j; simp only [mm,Rat.add_mul,total_add]

theorem mm_sub_left (I : List α) (A B : Matrix β α) (C : Matrix α γ) :
    mm I (fun i j => A i j - B i j) C = fun i j => mm I A C i j - mm I B C i j := by
  funext i j
  simp only [mm]
  rw [← total_sub]; apply total_congr; intros; grind

theorem mm_add_right (I : List α) (A : Matrix β α) (B C : Matrix α γ) :
    mm I A (fun i j => B i j + C i j) = fun i j => mm I A B i j + mm I A C i j := by
  funext i j; simp only [mm,Rat.mul_add,total_add]

theorem mm_transpose (I : List α) (A : Matrix β α) (B : Matrix α γ) :
    transpose (mm I A B) = mm I (transpose B) (transpose A) := by
  funext i j
  exact total_congr fun _ _ => Rat.mul_comm _ _

theorem mm_left_id [DecidableEq α] {I : List α} (d : I.Nodup) (A : Matrix α β)
    {i : α} (hi : i ∈ I) (j : β) : mm I δ A i j = A i j := total_δ d hi _

theorem mm_right_id [DecidableEq α] {I : List α} (d : I.Nodup) (A : Matrix β α)
    (j : β) {i : α} (hi : i ∈ I) : mm I A δ j i = A j i := by
  unfold mm
  rw [total_congr (g := fun k => δ i k * A j k) (fun k _ => by rw [δ_symm k,Rat.mul_comm])]
  exact total_δ d hi (A j)

def Inverse [DecidableEq α] (I : List α) (J : List β) (A : Matrix α β) (B : Matrix β α) :=
  ∀ i ∈ I, ∀ j ∈ I, mm J A B i j = δ i j

variable [DecidableEq α] {I : List α} {J : List β} {A : Matrix α β} {B : Matrix β α}

theorem cancel_row (d : I.Nodup) (hz : minor A I J ≠ 0) {f : α → Rat}
    (h : ∀ j ∈ J, total I (fun k => f k * A k j) = 0) {i : α} (hi : i ∈ I) : f i = 0 := by
  let E := fun k l => δ k l + δ i k * f l
  have g : minor (mm I E A) I J = minor A I J := by
    apply minor_congr
    intro k hk j hj
    unfold E mm
    simp only [Rat.add_mul,Rat.mul_assoc,total_add,mul_total]
    rw [total_δ d hk (fun l => A l j),h j hj]; grind
  have z : det E I = 1 + f i := by
    rw [show E = (fun k l => δ k l + δ i k * f l) from rfl,det_rankOne d (δ i) f,dot,total_δ d hi]
  rw [minor_mm I d _ _ _ _ rfl,show minor E I I = 1+f i from z] at g
  grind

theorem Inverse.product (h : Inverse I J A B) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) : minor A I J * minor B J I = 1 := by
  rw [← minor_mm J e _ _ _ _ len,minor_congr h]
  exact det_id d

theorem Inverse.left_ne (h : Inverse I J A B) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) : minor A I J ≠ 0 := by
  have := h.product d e len
  intro z; rw [z,Rat.zero_mul] at this; grind

theorem Inverse.symm [DecidableEq β] (h : Inverse I J A B) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) : Inverse J I B A := by
  have hz : minor B J I ≠ 0 := by
    have := h.product d e len
    intro z; rw [z,Rat.mul_zero] at this; grind
  intro i hi j hj
  let f := fun k => mm I B A i k - δ i k
  have u : ∀ a ∈ I, total J (fun k => f k * B k a) = 0 := by
    intro a ha
    change mm J (fun i k => mm I B A i k - δ i k) B i a = 0
    simp only [mm_sub_left J (mm I B A) δ B,mm_assoc,mm_left_id e B hi]
    have eq : mm I B (mm J A B) i a = mm I B δ i a :=
      mm_congr (fun _ _ => rfl) (fun k hk => h k hk a ha)
    rw [eq,mm_right_id d B i ha,Rat.sub_self]
  have z := cancel_row e hz u hj
  unfold f at z; grind

theorem Inverse.update [DecidableEq β] [DecidableEq γ] (h : Inverse I J A B)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {K : List γ} (dk : K.Nodup) (X : Matrix α γ) (Y : Matrix γ β) :
    minor (fun i j => A i j + mm K X Y i j) I J =
      minor A I J * det (fun i j => δ i j + mm I (mm J Y B) X i j) K := by
  let E := fun i j => δ i j + mm K X (mm J Y B) i j
  have eq : minor (fun i j => A i j + mm K X Y i j) I J = minor (mm I E A) I J := by
    apply minor_congr
    intro i hi j hj
    unfold E
    simp only [mm_add_left I δ (mm K X (mm J Y B)) A,mm_left_id d _ hi,mm_assoc]
    have tr : ∀ k ∈ K, mm J Y (mm I B A) k j = Y k j := by
      intro k _
      rw [mm_congr (B' := δ) (A' := Y) (fun _ _ => rfl)
        (fun l hl => h.symm d e len l hl j hj),mm_right_id e _ _ hj]
    rw [mm_congr (I := K) (A' := X) (B' := Y) (i := i) (j := j)
      (A := X) (B := mm J Y (mm I B A)) (fun _ _ => rfl) tr]
  rw [eq,minor_mm I d _ _ _ _ rfl,Rat.mul_comm]
  exact congrArg (minor A I J * ·) (sylvester d dk X (mm J Y B))

theorem Inverse.rankOne [DecidableEq β] (h : Inverse I J A B)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    (x : α → Rat) (y : β → Rat) :
    minor (fun i j => A i j + x i * y j) I J =
      minor A I J * (1 + total I (fun i => total J (fun j => y j * B j i) * x i)) := by
  have u := h.update d e len (K := [()]) (by simp) (fun i _ => x i) (fun _ j => y j)
  simpa only [mm,total_cons,total_nil,Rat.add_zero,det,expand,lap_cons,δ_self,
    lap_nil,minor_empty,Rat.mul_one,Rat.sub_eq_add_neg,Rat.neg_zero] using u

theorem Inverse.change_entry [DecidableEq β] (h : Inverse I J A B)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {i : α} (hi : i ∈ I) {j : β} (hj : j ∈ J) (t : Rat) :
    minor (fun k l => A k l + δ i k * (δ j l * t)) I J =
      minor A I J * (1 + t * B j i) := by
  rw [h.rankOne d e len]
  have g : ∀ k, total J (fun l => δ j l * t * B l k) = t * B j k := by
    intro k; simp only [Rat.mul_assoc]
    exact total_δ e hj (fun l => t * B l k)
  simp only [g]
  rw [total_congr (g := fun k => δ i k * (t * B j k)) (fun k _ => Rat.mul_comm _ _),
    total_δ d hi (fun k => t * B j k)]

end FJ.MaxDet
