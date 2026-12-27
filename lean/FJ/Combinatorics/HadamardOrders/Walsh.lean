import FJ.Combinatorics.HadamardOrders.Slots

/-! Walsh expansion on each of the two colours. -/
namespace Skew
variable {α : Type} {b : Nat}

def walsh : (n : Nat) → (Bits n → Mat α) → Bits n → Mat α
  | 0, f, _ => f ()
  | n+1, f, (false,t) => walsh n (fun u => f (false,u)) t + walsh n (fun u => f (true,u)) t
  | n+1, f, (true,t) => walsh n (fun u => f (false,u)) t + -walsh n (fun u => f (true,u)) t

def expand (W : Blocks (b+1) α) : Blocks (b+1) α :=
  fun i j => walsh b (fun u => W i (j.1,u)) j.2

theorem walsh_zero (n : Nat) (f : Bits n → Mat α) (x y : α) (e : ∀ i, f i x y = 0)
    (j : Bits n) : walsh n f j x y = 0 := by
  induction n with
  | zero => exact e ()
  | succ n ih =>
    obtain ⟨c,j⟩ := j
    have a := ih (fun u => f (false,u)) (fun u => e _) j
    have b := ih (fun u => f (true,u)) (fun u => e _) j
    cases c <;> simp [walsh,a,b]

theorem walsh_sign (n : Nat) (f : Bits n → Mat α) (x y : α) (i : Bits n)
    (e : ∀ u, On (u = i) (f u x y)) (j : Bits n) : Sign (walsh n f j x y) := by
  induction n with
  | zero =>
    have t : i = () := by cases i; rfl
    exact (e ()).1 t.symm
  | succ n ih =>
    obtain ⟨c,j⟩ := j
    obtain ⟨d,i⟩ := i
    cases d
    · have a := ih (fun u => f (false,u)) i
        (fun u => (e (false,u)).change (by grind)) j
      have z := walsh_zero n (fun u => f (true,u)) x y
        (fun u => (e (true,u)).2 (by grind)) j
      cases c <;> simpa [walsh,z] using a
    · have a := ih (fun u => f (true,u)) i
        (fun u => (e (true,u)).change (by grind)) j
      have z := walsh_zero n (fun u => f (false,u)) x y
        (fun u => (e (false,u)).2 (by grind)) j
      cases c <;> simp [walsh,z,Sign] at * <;> grind

variable [Index α] [DecidableEq α]

theorem butterfly (a b c d : Mat α) :
    (a+b) * (c+d)ᵀ + (a + -b) * (c + -d)ᵀ = 2 •ₘ (a * cᵀ + b * dᵀ) := by
  simp only [tr_add,tr_neg,add_mul,mul_add,neg_mul,mul_neg]
  ext; simp only [add_at,scale_at,neg_at]; omega

theorem bsum_scale (a : Int) (n : Nat) (f : Bits n → Mat α) :
    bsum n (fun t => a •ₘ f t) = a •ₘ bsum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bsum]
    rw [← ih]
    apply congrArg (bsum _)
    funext; ext; simp [Int.mul_add]

theorem walsh_norm (n : Nat) (f g : Bits n → Mat α) :
    bsum n (fun t => walsh n f t * (walsh n g t)ᵀ) =
      (2^n:Int) •ₘ bsum n (fun t => f t * (g t)ᵀ) := by
  induction n with
  | zero => ext; simp [bsum,walsh]
  | succ n ih =>
    simp only [bsum,walsh,butterfly,bsum_scale,bsum_add,ih]
    ext; simp only [add_at,scale_at,Int.pow_succ]; grind


theorem expanded_rows {a : Int} {W : Blocks (b+1) α} (e : Rows W a) :
    Rows (expand W) (2^b*a) := by
  intro i j
  have z := e i j
  rw [bsum,bsum_add] at z
  simp only [expand,bsum,bsum_add,walsh_norm]
  have r (U V : Mat α) : (2^b:Int) •ₘ U + (2^b:Int) •ₘ V = (2^b:Int) •ₘ (U+V) := by
    ext; simp [Int.mul_add]
  rw [r,z]
  split <;> ext <;> simp [Int.mul_assoc]

end Skew
