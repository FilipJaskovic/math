import FJ.Combinatorics.HadamardOrders.Ordinary

/-! Finite sums of integer matrices and Laurent Gram identities. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β γ : Type} {h v : Nat}
variable [Index α] [Index β] [Index γ] [DecidableEq α] [DecidableEq β]

def total (f : β → Mat α) : Mat α := ⟨fun i j => sum elems (fun t => f t i j)⟩

theorem total_at (f : β → Mat α) (i j) :
    total f i j = sum elems (fun t => f t i j) := rfl

theorem total_swap (f : β → γ → Mat α) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  ext i j; exact sum_swap _ _ (fun s t => f s t i j)

theorem total_pair (f : β × γ → Mat α) :
    total f = total (fun x => total (fun y => f (x,y))) := by
  ext i j; exact sum_pairs _ _ (fun t => f t i j)

theorem total_bool (f : Bool → Mat α) :
    total f = f false + f true := by
  ext i j
  change sum [false,true] (fun t => f t i j) = _
  rw [sum_cons,sum_cons]
  simp [sum]

theorem total_zero : total (fun _ : β => (0 : Mat α)) = 0 := by
  ext; apply sum_vanish; intro; rfl

theorem total_add (f g : β → Mat α) :
    total (fun i => f i + g i) = total f + total g := by
  ext i j; apply sum_add _ (fun t => f t i j) (fun t => g t i j)

theorem total_scale (a : Int) (f : β → Mat α) :
    total (fun i => a •ₘ f i) = a •ₘ total f := by
  ext i j; apply sum_scale _ a (fun t => f t i j)

theorem total_mul (X : Mat α) (f : β → Mat α) :
    total (fun i => f i * X) = total f * X := by
  ext i j
  simp only [total_at,mul_at,← sum_scale_right]
  exact sum_swap _ _ (fun t k => f t i k * X k j)

theorem mul_total (X : Mat α) (f : β → Mat α) :
    total (fun i => X * f i) = X * total f := by
  ext i j
  simp only [total_at,mul_at,← sum_scale]
  exact sum_swap _ _ (fun t k => X i k * f t k j)

theorem total_tensor (X : Mat α) (f : γ → Mat β) :
    total (fun i => X ⊗ f i) = X ⊗ total f := by
  ext i j; simp only [total_at,tensor_at,sum_scale]

theorem total_reindex (e : β → γ) (unique : ∀ y, ∃ x, ∀ t, e t = y ↔ t = x)
    (f : γ → Mat α) : total (fun t => f (e t)) = total f := by
  classical
  ext i j
  let g (x : β) (y : γ) := if e x = y then f y i j else 0
  have r (x : β) : sum elems (g x) = f (e x) i j := by
    unfold g
    rw [sum_delta elems nodup,if_pos (mem _)]
  have c (y : γ) : sum elems (fun x => g x y) = f y i j := by
    obtain ⟨x,hx⟩ := unique y
    rw [sum_single elems nodup x (mem x)]
    · simp [g,hx]
    · intro t h; simp [g,hx,h]
  rw [total_at,total_at,← show sum elems (fun x => sum elems (g x)) =
    sum elems (fun t => f (e t) i j) by simp only [r]]
  rw [sum_swap _ _ g]; simp only [c]

theorem total_congr {f g : β → Mat α} (e : ∀ t, f t = g t) :
    total f = total g := congrArg total (funext e)

theorem sum_flip (e : β → β) (inv : ∀ t, e (e t) = t) (f : β → Mat α) :
    total (fun i => f (e i)) = total f := by
  apply total_reindex e
  intro y
  exact ⟨e y, fun t => ⟨fun h => by rw [← h,inv], fun h => by rw [h,inv]⟩⟩

/-- Test the coefficients of the product F* G against φ. -/
def cross (F G : Fin h → Mat α) (φ : Int → Int) : Mat α :=
  total fun i => total fun j => φ ((j.val:Int)-i.val) •ₘ ((F i)ᵀ * G j)

def Normal (F : Fin h → Mat α) (n : Int) :=
  ∀ φ : Int → Int, cross F F φ = (n*φ 0) •ₘ 1

theorem cross_at (F G : Fin h → Mat α) (φ : Int → Int) (x y : α) :
    cross F G φ x y = sum elems (fun k => correlation (fun i => F i k x)
      (fun j => G j k y) φ) := by
  simp only [cross,total_at,scale_at,mul_at,tr_at,← sum_scale,correlation]
  rw [sum_triple elems elems elems (fun (k : α) (i j : Fin h) =>
    F i k x * G j k y * φ ((j.val:Int)-i.val))]
  simp only [Int.mul_comm (φ _) _]

theorem cross_transpose (F : Fin h → Mat α) (φ : Int → Int) (x y : α) :
    cross (fun i => (F i)ᵀ) (fun j => (F j)ᵀ) φ x y =
      sum elems (fun k => correlation (fun i => F i x k) (fun j => F j y k) φ) :=
  cross_at _ _ _ _ _

theorem shifted_comm (e : h+0 ≤ v) (f g : Fin h → Int) :
    (cyclic e f)ᵀ * cyclic e g = cyclic e g * (cyclic e f)ᵀ := by
  have t : (cyclic e f)ᵀ = total (fun i => f i •ₘ (shift (slot e i))ᵀ) := rfl
  have s : cyclic e g = total (fun j => g j •ₘ shift (slot e j)) := rfl
  rw [t,s]
  simp only [← total_mul,← mul_total,shift_tr,scale_mul,mul_scale,← total_scale]
  rw [total_swap (fun j i => g j •ₘ (f i •ₘ (shift (-slot e i) * shift (slot e j))))]
  apply total_congr; intro i; apply total_congr; intro j
  rw [shift_comm]
  ext; simp only [scale_at]; grind

def blow (e : h+0 ≤ v) (F : Fin h → Mat α) : Mat (α × Fin v) :=
  ⟨fun x y => cyclic e (fun i => F i y.1 x.1) x.2 y.2⟩

theorem blow_normal (e : h+0 ≤ v) {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    blow e F * (blow e F)ᵀ = n •ₘ 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  have a := congrArg (fun M : Mat α => M x y) (H (residue i j))
  simp only [cross_at,residue_zero] at a
  rw [mul_at]
  change sum (pairs elems elems)
    (fun p : α × Fin v => cyclic e (fun t => F t p.1 x) i p.2 *
      cyclic e (fun t => F t p.1 y) j p.2) = _
  rw [sum_pairs]
  change sum elems (fun k => (cyclic e (fun t => F t k x) *
    (cyclic e (fun t => F t k y))ᵀ) i j) = _
  simp only [cyclic_mul]
  rw [a]
  simp only [scale_at,one_at,Prod.mk.injEq]; split <;> split <;> simp_all

theorem reverse_residue (e : h+0 ≤ v) {F : Fin h → Mat α} {n : Int}
    (H : Normal F n) (i j : Fin v) :
    cross (fun t => (F t)ᵀ) (fun t => (F t)ᵀ) (residue i j) =
      (n*residue i j 0) •ₘ 1 := by
  ext x y
  have a := congrArg (fun M : Mat (α × Fin v) => M (x,j) (y,i))
    (flip_gram (blow_normal e H))
  rw [mul_at] at a
  change sum (pairs elems elems)
    (fun p : α × Fin v => cyclic e (fun t => F t x p.1) p.2 j *
      cyclic e (fun t => F t y p.1) p.2 i) = _ at a
  rw [sum_pairs] at a
  change sum elems (fun k => ((cyclic e (fun t => F t x k))ᵀ *
    cyclic e (fun t => F t y k)) j i) = _ at a
  have z (f g : Fin h → Int) :
      ((cyclic e f)ᵀ * cyclic e g) j i = correlation f g (residue i j) := by
    change ((cyclic e f)ᵀ * cyclic e g)ᵀ i j = _
    rw [tr_mul,tr_tr,shifted_comm,cyclic_mul]
  simp only [z] at a
  rw [cross_transpose,a,residue_zero]
  by_cases hx : x = y <;> by_cases he : i = j <;> simp [hx,he,eq_comm (a:=j)]

def decode (h : Nat) (i : Fin (2*h+1)) : Int :=
  if i.val ≤ h then -(i.val:Int) else (2*h+1:Int)-i.val

theorem read_residue (φ : Int → Int) (d : Int) (lo : -(h:Int) ≤ d) (hi : d ≤ h) :
    sum elems (fun i : Fin (2*h+1) => φ (decode h i) *
      residue (⟨0,by omega⟩ : Fin (2*h+1)) i d) = φ d := by
  let v := 2*h+1
  let t : Fin (2*h+1) := ⟨((v:Int)-d).toNat % v, Nat.mod_lt _ (by unfold v; omega)⟩
  have dt : decode h t = d := by
    simp only [decode,t]
    by_cases hd : d > 0
    · rw [Nat.mod_eq_of_lt (by unfold v; omega)]
      simp only [v]; split <;> omega
    · rw [Nat.mod_eq_sub_mod (by unfold v; omega),Nat.mod_eq_of_lt (by unfold v; omega)]
      simp only [v]; split <;> omega
  rw [sum_single elems nodup t (mem t)]
  · rw [dt]; simp [residue,delta,t,v]
  · intro j ne
    have neq : j.val ≠ (((2*h+1:Nat):Int)-d).toNat % (2*h+1) :=
      fun q => ne (Fin.ext q)
    simp only [residue,delta,Nat.zero_le,if_true,Nat.sub_zero,if_neg neq,Int.mul_zero]

theorem scale_twice (a b : Int) (X : Mat α) :
    a •ₘ (b •ₘ X) = (a*b) •ₘ X := by ext; simp [Int.mul_assoc]

theorem total_scalar (f : β → Int) (X : Mat α) :
    total (fun i => f i •ₘ X) = sum elems f •ₘ X := by
  ext i j; simp only [scale_at,total_at,sum_scale_right]

theorem cross_read (F : Fin h → Mat α) (φ : Int → Int) :
    cross F F φ = total (fun i : Fin (2*h+1) =>
      φ (decode h i) •ₘ cross F F (residue ⟨0,by omega⟩ i)) := by
  let z : Fin (2*h+1) := ⟨0,by omega⟩
  let T (i : Fin (2*h+1)) (s t : Fin h) :=
    φ (decode h i) •ₘ (residue z i ((t.val:Int)-s.val) •ₘ ((F s)ᵀ * F t))
  simp only [cross,← total_scale]
  rw [total_swap (fun i s => total (T i s))]
  apply total_congr; intro s
  rw [total_swap (fun i t => T i s t)]
  apply total_congr; intro t
  simp only [T,scale_twice,total_scalar]
  rw [read_residue φ _ (by omega) (by omega)]

/-- Square Laurent Gram identities reverse, by evaluation on a cycle long
enough to separate every difference of two coefficient indices. -/
theorem Normal.transpose {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    Normal (fun i => (F i)ᵀ) n := by
  intro φ
  rw [cross_read]
  simp only [reverse_residue (v:=2*h+1) (by omega) H,scale_twice,
    Int.mul_left_comm (φ _) n, total_scalar,sum_scale]
  rw [read_residue φ 0 (by omega) (by omega)]

end Skew.Poly
