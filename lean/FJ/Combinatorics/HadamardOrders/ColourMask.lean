import FJ.Combinatorics.HadamardOrders.Masks

/-! The order-32 selector for the two colours. -/
namespace Skew.Growth
open Split Poly
set_option maxHeartbeats 800000

def d : Bool → Bool → Mat J
  | false, false => D₀₀
  | false, true  => D₀₁
  | true,  false => D₁₀
  | true,  true  => D₁₁

theorem links_d (i j : Bool) : Links leftTile.base rightTile.base (d i j) := by
  have h : Compatible (d i j) := by
    cases i <;> cases j
    · exact c₀₀
    · exact c₀₁
    · exact c₁₀
    · exact c₁₁
  exact ⟨h.skew,h.sym⟩

def E (i k : Bool) := d i false * (d k false)ᵀ

theorem same_d (i j k : Bool) : d i j * (d k j)ᵀ = E i k := by
  cases j
  · rfl
  · cases i <;> cases k
    · exact e₀₀
    · exact e₀₁
    · exact e₁₀
    · exact e₁₁

theorem mixed (i k : Bool) : d i false * (d k true)ᵀ = 0 := by
  cases i <;> cases k
  · exact z₀₀
  · exact z₀₁
  · exact z₁₀
  · exact z₁₁

theorem diff_d (i j k l : Bool) (h : j ≠ l) : d i j * (d k l)ᵀ = 0 := by
  cases j <;> cases l <;> first | contradiction | exact mixed i k | exact flip_zero (mixed k i)

def colour : Masks Bool J 32 16 where
  L := leftTile.base
  R := rightTile.base
  B := d
  E := E
  link := links_d
  same := same_d
  diff := diff_d
  norm := by rw [total_bool]; exact partition

theorem chosen (x y : J) : ∃ c d', ∀ i j,
    On (i = c ∧ j = d') (d i j x y) := by
  rcases support x y with ⟨s,t,r,g,_⟩ | ⟨s,t,r,g,_⟩ | ⟨s,t,r,g,_⟩ | ⟨s,t,r,g,_⟩
  · exact ⟨false,false,fun i j => by cases i <;> cases j <;> simp [On,d,s,t,r,g]⟩
  · exact ⟨false,true,fun i j => by cases i <;> cases j <;> simp [On,d,s,t,r,g]⟩
  · exact ⟨true,false,fun i j => by cases i <;> cases j <;> simp [On,d,s,t,r,g]⟩
  · exact ⟨true,true,fun i j => by cases i <;> cases j <;> simp [On,d,s,t,r,g]⟩

end Skew.Growth
