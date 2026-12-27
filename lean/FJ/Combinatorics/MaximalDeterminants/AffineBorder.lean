import FJ.Combinatorics.MaximalDeterminants.Affine
import FJ.Combinatorics.MaximalDeterminants.Corner

/-! Exact determinant transfer through a complete affine plane. -/

namespace FJ.MaxDet

variable {α β γ η ι : Type}

theorem enumerate (I : List α) : (List.finRange I.length).map I.get = I := by
  apply List.ext_getElem <;> simp

theorem Signs.le_max {I : List α} {A : Matrix α α} (g : Signs A I I) :
    det A I * det A I ≤ D2 I.length := by
  let B : Square I.length := fun i j => A (I.get i) (I.get j)
  have f : SignSquare B := fun i _ j _ => g _ (I.get_mem i) _ (I.get_mem j)
  have t := det_map A I.get (List.finRange I.length)
  rw [enumerate] at t
  rw [t]
  exact le_D2 f

theorem join_signs {I : List α} {J : List β} {K : List γ} {L : List η}
    {A : Matrix α γ} {B : Matrix α η} {C : Matrix β γ} {D : Matrix β η}
    (a : Signs A I K) (b : Signs B I L) (c : Signs C J K) (d : Signs D J L) :
    Signs (join A B C D) (tagged I J) (tagged K L) := by
  intro i hi j hj
  cases i <;> cases j <;> simp only [mem_left,mem_right,join] at *
  · exact a _ hi _ hj
  · exact b _ hi _ hj
  · exact c _ hi _ hj
  · exact d _ hi _ hj

def copies (γ : Type) (A : Matrix α β) : Matrix (γ × α) β := fun x j => A x.2 j
def blowup (γ : Type) (C : Matrix α α) : Matrix (γ × α) (γ × α) := fun x y => C x.2 y.2

theorem copies_sign {I : List α} {D : List β} {X : Matrix α β} (P : List γ) (h : Signs X I D) :
    Signs (copies γ X) (pairs P I) D := fun _ hx => h _ (mem_pairs.mp hx).2

variable [DecidableEq α] [DecidableEq γ]
  {I : List α} {P : List γ} {a : Rat} {C : Matrix α α}

theorem weighted_blowup (di : I.Nodup) (dp : P.Nodup) (p : 0 < (P.length : Rat))
    (h : 0 < a) (C : Matrix α α) :
    weighted (fun _ => ((P.length : Rat)*a)⁻¹) (blowup γ C) (pairs P I) =
    weighted (fun _ => a⁻¹) C I := by
  let u := ((P.length : Rat)*a)⁻¹
  let U : Matrix (γ × α) α := fun i j => u * C i.2 j
  let V : Matrix α (γ × α) := fun j i => δ j i.2
  have x (i : γ × α) (j : γ × α) (hj : j ∈ pairs P I) :
      mm I U V i j = u * C i.2 j.2 := by
    unfold mm V
    rw [total_congr (g := fun z => δ j.2 z * U i z) (fun _ _ => by rw [δ_symm,Rat.mul_comm])]
    exact total_δ di (mem_pairs.mp hj).2 _
  have y (i : α) (hi : i ∈ I) (j : α) : mm (pairs P I) V U i j = a⁻¹*C i j := by
    unfold mm V U
    simp only [total_pairs,total_const]; rw [total_δ di hi (fun z => u * C z j)]
    unfold u; rw [Rat.inv_mul_rev]; grind
  rw [weighted_eq (fun _ _ => Rat.inv_pos.mpr (Rat.mul_pos p h)),
    weighted_eq (fun _ _ => Rat.inv_pos.mpr h)]
  refine Eq.trans ?_ ((sylvester (pairs_nodup dp di) di U V).trans ?_)
  · exact minor_congr fun i _ j hj => congrArg (δ i j + ·) (x i j hj).symm
  · exact minor_congr fun i hi j _ => congrArg (δ i j + ·) (y i hi j)

variable [DecidableEq ι] [DecidableEq β] {K : List ι} {b : Rat}
  {L : ι → Matrix γ γ} {A : ι → Matrix α α} {D : List β} {X Y : Matrix α β}

theorem AffinePlane.borderGram (h : AffinePlane P K L b)
    (f : ∀ i ∈ K, Orthogonal I I (A i) a) (g : BorderGram I D (msum K A) X Y a C) :
    BorderGram (pairs P I) D (lineLift K L A) (copies γ X) (copies γ Y)
      ((P.length : Rat)*a) (blowup γ C) := by
  constructor
  · intro i hi j hj
    have e := g.frame i hi j hj
    change total (pairs P I) (fun z => Y z.2 i * Y z.2 j) = _
    simp only [total_pairs,total_const]; rw [Rat.mul_assoc]
    exact congrArg ((P.length : Rat) * ·) e
  · rintro ⟨x,u⟩ hx j hj
    obtain ⟨t,r⟩ := mem_pairs.mp hx
    unfold copies
    rw [h.constant A I Y t u j,g.kernel u r j hj,Rat.mul_zero]
  · intro x hx y hy
    rw [h.gram f x hx y hy,h.pointCount,blowup]
    change _ + FJ.MaxDet.gram D X x.2 y.2 = _
    have := g.core x.2 (mem_pairs.mp hx).2 y.2 (mem_pairs.mp hy).2
    grind

theorem AffinePlane.determinant (h : AffinePlane P K L b)
    (di : I.Nodup) (dp : P.Nodup) (dd : D.Nodup) (p : 0 < (P.length : Rat)) (t : 0 < a)
    (f : ∀ i ∈ K, Orthogonal I I (A i) a) (g : BorderGram I D (msum K A) X Y a C)
    (B : Matrix β β) :
    let M := join B (transpose (copies γ Y)) (copies γ X) (lineLift K L A)
    let T := tagged D (pairs P I)
    det M T * det M T =
      ((P.length : Rat)*a)^T.length * weighted (fun _ => a⁻¹) C I := by
  have z := h.borderGram f g
  have q := Rat.mul_pos p t
  dsimp only
  rw [z.filled (Rat.ne_of_gt q) (pairs_nodup dp di) dd B,
    z.det_sq q (pairs_nodup dp di) dd,weighted_blowup di dp p t,length_tagged]

theorem AffinePlane.maximal_lower (h : AffinePlane P K L b)
    (di : I.Nodup) (dp : P.Nodup) (dd : D.Nodup) (p : 0 < P.length) (t : 0 < I.length)
    (f : ∀ i ∈ K, Hadamard I I (A i)) (s : Signs (msum K A) I I)
    (x : Signs X I D) (y : Signs Y I D) (g : BorderGram I D (msum K A) X Y I.length C) :
    let m := P.length*I.length
    ((m : Nat) : Rat)^(D.length+m) * weighted (fun _ => (I.length : Rat)⁻¹) C I ≤
      D2 (D.length+m) := by
  let B : Matrix β β := fun _ _ => 1
  have l := (join_signs (I := D) (K := D) (A := B) (fun _ _ _ _ => .inl rfl)
    (copies_sign P y).transposed (copies_sign P x) (h.lift_signs (fun i hi => (f i hi).1) s)).le_max
  rw [h.determinant di dp dd (Rat.natCast_pos.mpr p) (Rat.natCast_pos.mpr t)
      (fun i hi => (f i hi).2) g B,length_tagged,length_pairs] at l
  dsimp only
  rw [Rat.natCast_mul]; exact l

end FJ.MaxDet
