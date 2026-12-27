import FJ.Combinatorics.MaximalDeterminants.Inverse

/-! Orthogonal arrays and exact determinants under one or two entry changes. -/

namespace FJ.MaxDet

variable {α β γ η : Type}

def Orthogonal [DecidableEq α] (I : List α) (J : List β) (A : Matrix α β) (a : Rat) :=
  ∀ i ∈ I, ∀ k ∈ I, gram J A i k = a * δ i k

def Hadamard [DecidableEq α] (I : List α) (J : List β) (A : Matrix α β) :=
  Signs A I J ∧ Orthogonal I J A J.length

def scaledTranspose (a : Rat) (A : Matrix α β) : Matrix β α := fun j i => A i j / a

def edit [DecidableEq α] [DecidableEq β] (A : Matrix α β) (i : α) (j : β) (t : Rat) :
    Matrix α β := fun k l => A k l + δ i k * (δ j l * t)

def flip [DecidableEq α] [DecidableEq β] (A : Matrix α β) (i : α) (j : β) :=
  edit A i j (-2*A i j)

theorem det_two (A : Matrix Bool Bool) :
    det A [false,true] = A false false * A true true - A false true * A true false := by
  simp only [det,expand,lap_cons,lap_nil,minor_empty]; grind

variable [DecidableEq α] {I : List α} {J : List β} {A : Matrix α β} {a : Rat}

theorem Orthogonal.inverse (h : Orthogonal I J A a) (ha : a ≠ 0) :
    Inverse I J A (scaledTranspose a A) := by
  intro i hi k hk
  unfold mm scaledTranspose
  simp only [Rat.div_def,← Rat.mul_assoc,total_mul]
  change gram J A i k * a⁻¹ = _
  rw [h i hi k hk]
  have := Rat.mul_inv_cancel _ ha
  grind

theorem Orthogonal.det_sq (h : Orthogonal I J A a) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) : minor A I J * minor A I J = a ^ I.length := by
  rw [← gram_det e _ _ len,det,minor_congr h,scale_const I δ a I,
    show minor δ I I = 1 from det_id d,Rat.mul_one]

theorem Orthogonal.tensor [DecidableEq γ] (h : Orthogonal I J A a)
    {K : List γ} {L : List η} {B : Matrix γ η} {b : Rat} (g : Orthogonal K L B b) :
    Orthogonal (pairs I K) (pairs J L) (tensor A B) (a*b) := by
  intro x hx y hy
  obtain ⟨i,k⟩ := mem_pairs.mp hx
  obtain ⟨j,l⟩ := mem_pairs.mp hy
  rw [tensor_gram,FJ.MaxDet.tensor,h _ i _ j,g _ k _ l,δ_pair]
  grind

theorem Hadamard.tensor [DecidableEq γ] (h : Hadamard I J A)
    {K : List γ} {L : List η} {B : Matrix γ η} (g : Hadamard K L B) :
    Hadamard (pairs I K) (pairs J L) (tensor A B) := by
  refine ⟨tensor_signs h.1 g.1,?_⟩
  rw [length_pairs,Rat.natCast_mul]
  exact h.2.tensor g.2

variable [DecidableEq β]

theorem Orthogonal.transposed (h : Orthogonal I J A a) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (ha : a ≠ 0) : Orthogonal J I (transpose A) a := by
  have g := (h.inverse ha).symm d e len
  intro j hj l hl
  have w := g j hj l hl
  unfold mm scaledTranspose at w
  simp only [Rat.div_def] at w
  have z : gram I (transpose A) j l * a⁻¹ = δ j l := by
    unfold gram mm transpose
    rw [← total_mul,← w]; apply total_congr; intros; grind
  have := Rat.mul_inv_cancel _ ha
  grind

theorem Hadamard.transposed (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (p : 0 < J.length) : Hadamard J I (transpose A) := by
  refine ⟨h.1.transposed,?_⟩
  rw [len]
  exact h.2.transposed d e len (Rat.ne_of_gt (Rat.natCast_pos.mpr p))

theorem flip_at (A : Matrix α β) (i : α) (j : β) (k : α) (l : β) :
    flip A i j k l = if i = k ∧ j = l then -A k l else A k l := by
  unfold flip edit δ
  split <;> split <;> split <;> grind

theorem Signs.flipped (h : Signs A I J) (i : α) (j : β) : Signs (flip A i j) I J := by
  intro k hk l hl
  have e := h k hk l hl
  rw [flip_at]; unfold Sign at *; split <;> grind

theorem Inverse.change_two {B : Matrix β α} (h : Inverse I J A B)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {i k : α} {j l : β} (hi : i ∈ I) (hk : k ∈ I) (hj : j ∈ J) (hl : l ∈ J) (t u : Rat) :
    minor (edit (edit A i j t) k l u) I J = minor A I J *
      ((1+t*B j i)*(1+u*B l k) - (t*B j k)*(u*B l i)) := by
  let r : Bool → α := fun b => if b then k else i
  let c : Bool → β := fun b => if b then l else j
  let v : Bool → Rat := fun b => if b then u else t
  let X : Matrix α Bool := fun a b => δ (r b) a
  let Y : Matrix Bool β := fun b a => δ (c b) a * v b
  have mr (b : Bool) : r b ∈ I := by cases b <;> simp [r,hi,hk]
  have mc (b : Bool) : c b ∈ J := by cases b <;> simp [c,hj,hl]
  have g : (fun a b => A a b + mm [false,true] X Y a b) = edit (edit A i j t) k l u := by
    funext a b; simp [mm,X,Y,edit,r,c,v,Rat.add_zero,Rat.add_assoc]
  have h1 (b : Bool) (a : α) : mm J Y B b a = v b * B (c b) a := by
    unfold mm Y
    simp only [Rat.mul_assoc]
    exact total_δ e (mc b) (fun y => v b * B y a)
  have h2 (b b' : Bool) : mm I (mm J Y B) X b b' = v b * B (c b) (r b') := by
    change total I (fun a => mm J Y B b a * δ (r b') a) = _
    rw [total_congr (g := fun a => δ (r b') a * mm J Y B b a) (fun _ _ => Rat.mul_comm _ _),
      total_δ d (mr b') (mm J Y B b),h1]
  have up := h.update d e len (K := [false,true]) (by simp) X Y
  rw [g,det_two] at up
  simpa [h2,δ,r,c,v,Rat.zero_add] using up

theorem Hadamard.flip_one (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) :
    minor (flip A i j) I J = minor A I J * (1 - 2 / (J.length : Rat)) := by
  have p := Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_of_mem hj))
  unfold flip edit
  rw [(h.2.inverse p).change_entry d e len hi hj]
  have := (h.1 i hi j hj).square
  unfold scaledTranspose
  simp only [Rat.div_def]; grind

/-- Distinct entry changes, including the same-row and same-column cases. -/
theorem Hadamard.flip_two (h : Hadamard I J A) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) {i k : α} {j l : β}
    (hi : i ∈ I) (hk : k ∈ I) (hj : j ∈ J) (hl : l ∈ J)
    (ne : ¬ (i = k ∧ j = l)) :
    minor (flip (flip A i j) k l) I J = minor A I J *
      (1-4/(J.length : Rat) + 4*(1-A i j*A k l*A k j*A i l)/(J.length : Rat)^2) := by
  have p := Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_of_mem hj))
  rw [flip,flip_at,if_neg ne,flip,(h.2.inverse p).change_two d e len hi hk hj hl]
  have := (h.1 i hi j hj).square
  have := (h.1 k hk l hl).square
  unfold scaledTranspose
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
  grind

end FJ.MaxDet
