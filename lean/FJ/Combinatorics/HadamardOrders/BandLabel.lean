import FJ.Combinatorics.HadamardOrders.BandMasks

/-! Symmetric diagonal labels for bands with the same support. -/
namespace Skew.Band
open LocalFrames Poly
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [Index β] [DecidableEq α] [DecidableEq β]
  {q t : Int} {H K D E : Mat α}

def Full (a : Mat α) := ∀ i j, LocalFrames.Sign (a i j)
def blend (h k : Mat α) := X ⊗ h + Y ⊗ k
def side (d e h k : Mat α) := quad d h kᵀ (-e)

def OnMask (A : Mat α) (m : α → α → Bool) : Prop :=
  ∀ i j, if m i j then LocalFrames.Sign (A i j) else A i j = 0

theorem blend_mask {m : α → α → Bool} (h : OnMask H m) (k : OnMask K m) :
    OnMask (blend H K) (fun i j => m i.2 j.2) := by
  intro i j
  have hh := h i.2 j.2
  have hk := k i.2 j.2
  cases b : m i.2 j.2
  · simp only [b,Bool.false_eq_true,if_false] at hh hk
    simp [blend,hh,hk,b]
  · simp only [b,if_true] at hh hk
    rcases masks i.1 j.1 with ⟨sg,z⟩|⟨sg,z⟩
    · simpa [blend,z,b] using (Sign.prod sg hh)
    · simpa [blend,z,b] using (Sign.prod sg hk)

theorem diagonal_tensor (r s : Int) :
    (r •ₘ (1 : Mat α)) ⊗ (s •ₘ (1 : Mat β)) = (r*s) •ₘ 1 := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases e : i = u <;> by_cases f : j = v <;> simp [e,f]

theorem tensor_norm {a : Mat α} {b : Mat β} (h : Norm a q) (k : Norm b t) :
    Norm (a ⊗ b) (q*t) := by
  constructor <;> simp only [tr_tensor,tensor_mul,h.rows,h.cols,k.rows,k.cols,diagonal_tensor]

theorem blend_rows (x y : Mat Eight) (e : x * yᵀ = 0)
    (a : x * xᵀ + y * yᵀ = 8 •ₘ 1)
    (h : Norm H q) (k : Norm K q) :
    (x ⊗ H + y ⊗ K) * (x ⊗ H + y ⊗ K)ᵀ = (8*q) •ₘ 1 := by
  have f := congrArg tr e
  rw [tr_mul,tr_tr,tr_zero] at f
  have z (B : Mat α) : (0 : Mat Eight) ⊗ B = 0 := by ext; simp
  simp only [tr_add,tr_tensor,mul_add,add_mul,tensor_mul,e,f,z,
    h.rows,k.rows,zero_add,add_zero]
  have add (A B : Mat Eight) (C : Mat α) :
      A ⊗ C + B ⊗ C = (A+B) ⊗ C := by ext; simp [Int.add_mul]
  rw [add,a,diagonal_tensor]

theorem blend_norm (h : Norm H q) (k : Norm K q) : Norm (blend H K) (8*q) :=
  ⟨blend_rows X Y rows0 rows8 h k,
    blend_rows Xᵀ Yᵀ cols0 cols8 h.rev k.rev⟩

theorem intertwine (a : D * H = K * E) (b : D * K = H * E) :
    (P ⊗ D) * blend H K = blend H K * (Q ⊗ E) := by
  simp only [blend,mul_add,add_mul,tensor_mul,a,b,routeX,routeY]
  ext; simp [Int.add_comm]

structure Pair (d e h k : Mat α) (t q : Int) : Prop where
  ds : dᵀ = d
  es : eᵀ = e
  dn : Norm d t
  en : Norm e t
  hn : Norm h q
  kn : Norm k q
  first : d*h = k*e
  second : d*k = h*e

theorem Pair.lift (a : Pair D E H K t q) :
    Pair (P ⊗ D) (Q ⊗ E) (blend H K) (blend H K) (8*t) (8*q) :=
  ⟨by rw [tr_tensor,transposeP,a.ds], by rw [tr_tensor,transposeQ,a.es],
   tensor_norm normP a.dn, tensor_norm normQ a.en,
   blend_norm a.hn a.kn, blend_norm a.hn a.kn,
   intertwine a.first a.second, intertwine a.first a.second⟩

theorem side_symmetric (a : Pair D E H H t q) :
    (side D E H H)ᵀ = side D E H H := by
  simp only [side,quad_tr,tr_neg,tr_tr,a.ds,a.es]

theorem side_gram (a : Pair D E H K t q) :
    side D E H K * (side D E H K)ᵀ = (t+q) •ₘ 1 := by
  have u := congrArg tr a.second
  rw [tr_mul,tr_mul] at u
  have z (m : Mat α) : m + -m = 0 := by ext; simp; omega
  simp only [side,quad_tr,tr_neg,tr_tr,quad_mul,neg_mul,mul_neg,neg_neg,
    a.dn.rows,a.hn.rows,a.kn.cols,a.en.rows]
  rw [a.es] at u
  rw [a.es,a.second,z,u,z,quad_one]

def diagonal (D E H K : Mat α) :=
  side (P ⊗ D) (Q ⊗ E) (blend H K) (blend H K)

def diagonalMask (m : α → α → Bool) (x y : Bool × Eight × α) : Bool :=
  if x.1 = y.1 then true else
    if x.1 then m y.2.2 x.2.2 else m x.2.2 y.2.2

theorem diagonal_label (a : Pair D E H K t q) {m : α → α → Bool}
    (d : Full D) (e : Full E) (h : OnMask H m) (k : OnMask K m) :
    (diagonal D E H K)ᵀ = diagonal D E H K ∧
    diagonal D E H K * (diagonal D E H K)ᵀ = (8*t+8*q) •ₘ 1 ∧
    OnMask (diagonal D E H K) (diagonalMask m) := by
  refine ⟨side_symmetric a.lift, side_gram a.lift, ?_⟩
  rintro ⟨r,i⟩ ⟨s,j⟩
  cases r <;> cases s
  · exact LocalFrames.Sign.prod (signsP i.1 j.1) (d i.2 j.2)
  · exact blend_mask h k i j
  · exact blend_mask h k j i
  · have g := LocalFrames.Sign.prod (signsQ i.1 j.1) (e i.2 j.2)
    change LocalFrames.Sign (-(Q i.1 j.1 * E i.2 j.2))
    unfold LocalFrames.Sign at *
    omega

end Skew.Band
