import FJ.Combinatorics.HadamardOrders.BandLabel

/-! Block multiplication on arbitrary finite index types. -/
namespace Skew.Block
open Index Poly Band
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def atSite (A : Mat (α × β)) (i j : α) : Mat β := ⟨fun x y => A (i,x) (j,y)⟩
def packed (B : α → α → Mat β) : Mat (α × β) := ⟨fun i j => B i.1 j.1 i.2 j.2⟩

theorem block_ext {A B : Mat (α × β)} (h : ∀ i j, atSite A i j = atSite B i j) :
    A = B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrArg (fun T : Mat β => T x y) (h i j)

@[simp] theorem site_pack (B : α → α → Mat β) (i j : α) :
    atSite (packed B) i j = B i j := rfl
@[simp] theorem site_tr (A : Mat (α × β)) (i j : α) :
    atSite Aᵀ i j = (atSite A j i)ᵀ := rfl
@[simp] theorem site_scale (A : Mat (α × β)) (s : Int) (i j : α) :
    atSite (s •ₘ A) i j = s •ₘ atSite A i j := rfl
@[simp] theorem site_neg (A : Mat (α × β)) (i j : α) :
    atSite (-A) i j = -atSite A i j := rfl
@[simp] theorem site_add (A B : Mat (α × β)) (i j : α) :
    atSite (A+B) i j = atSite A i j + atSite B i j := rfl
@[simp] theorem site_zero (i j : α) : atSite (0 : Mat (α × β)) i j = 0 := rfl

theorem site_one (i j : α) :
    atSite (1 : Mat (α × β)) i j = if i = j then 1 else 0 := by
  by_cases e : i = j <;> ext x y <;> simp [atSite,e]

theorem site_mul (A B : Mat (α × β)) (i j : α) :
    atSite (A * B) i j = total fun k => atSite A i k * atSite B k j := by
  ext x y
  exact sum_pairs elems elems (fun t => A (i,x) t * B t (j,y))

theorem site_tensor (A : Mat α) (B : Mat β) (i j : α) :
    atSite (A ⊗ B) i j = A i j •ₘ B := rfl
theorem site_diag (B : Mat β) (i j : α) :
    atSite ((1 : Mat α) ⊗ B) i j = if i = j then B else 0 := by
  by_cases e : i = j <;> ext x y <;> simp [atSite,e]

theorem site_left (A : Mat (α × β)) (B : Mat β) (i j : α) :
    atSite ((1 ⊗ B)*A) i j = B * atSite A i j := by
  rw [site_mul,total_at_one i]
  · simp [site_diag]
  · intro l ne; simp [site_diag,Ne.symm ne]

theorem site_right (A : Mat (α × β)) (B : Mat β) (i j : α) :
    atSite (A*(1 ⊗ B)) i j = atSite A i j * B := by
  rw [site_mul,total_at_one j]
  · simp [site_diag]
  · intro l ne; simp [site_diag,ne]

theorem off_constant (i : α) (a : Int) (T : Mat β) :
    total (fun j => if i = j then 0 else a •ₘ T) =
      (a*((size α:Int)-1)) •ₘ T := by
  let f (j : α) : Int := if i = j then 0 else a
  have g : sum elems f = a*((size α:Int)-1) := by
    have d : sum elems (fun j : α => if i = j then a else 0) = a := by
      rw [sum_single elems nodup i (mem i)]
      · simp
      · intro j ne; simp [Ne.symm ne]
    have w (l : List α) : sum l (fun _ => a) = a*l.length := by
      induction l with
      | nil => simp [sum]
      | cons j l ih => rw [sum_cons,ih,List.length_cons,Int.natCast_add]; simp [Int.mul_add,Int.add_comm]
    have e : sum elems (fun _ : α => a) = sum elems f +
        sum elems (fun j => if i = j then a else 0) := by
      rw [← sum_add]
      apply congrArg (sum elems)
      funext j
      by_cases h : i = j <;> simp [f,h]
    rw [d,w] at e
    unfold size
    rw [Int.mul_sub,Int.mul_one]
    omega
  rw [← g,← total_scalar]
  apply total_congr; intro j
  by_cases e : i = j <;> ext <;> simp [f,e]

theorem cancellation (f : α → Mat β) (e : α → α)
    (u : ∀ y, ∃ x, ∀ t, e t = y ↔ t = x) (h : ∀ z, f z + f (e z) = 0) :
    total f = 0 := by
  have k : total f + total f = 0 := by
    calc
      _ = total f + total (fun z => f (e z)) := by rw [total_reindex e u f]
      _ = 0 := by rw [← total_add]; simp only [h,total_zero]
  ext i j
  have v := congrArg (fun M : Mat β => M i j) k
  simp only [add_at,zero_at] at *
  omega

end Skew.Block
