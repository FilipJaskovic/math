import FJ.Combinatorics.HadamardOrders.Bit

namespace Skew
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [Index β] [DecidableEq α] [DecidableEq β]

@[simp] theorem zero_tensor (U : Mat α) : (0 : Mat β) ⊗ U = 0 := by ext; simp
@[simp] theorem tensor_zero (U : Mat α) : U ⊗ (0 : Mat β) = 0 := by ext; simp
@[simp] theorem tr_zero : (0 : Mat α)ᵀ = 0 := rfl
@[simp] theorem zero_add (U : Mat α) : 0 + U = U := by ext; simp
@[simp] theorem add_zero (U : Mat α) : U + 0 = U := by ext; simp

theorem tensor_add (U : Mat α) (V W : Mat β) :
    U ⊗ (V + W) = U ⊗ V + U ⊗ W := by ext; simp [Int.mul_add]

theorem add_tensor (U V : Mat α) (W : Mat β) :
    (U + V) ⊗ W = U ⊗ W + V ⊗ W := by ext; simp [Int.add_mul]

theorem flip_zero {U V : Mat α} (e : U * Vᵀ = 0) : V * Uᵀ = 0 := by
  simpa only [tr_mul,tr_tr,tr_zero] using congrArg tr e

/-- Either both entries vanish, or exactly one of them is a sign.
The latter occurs precisely when p holds. -/
def Duel (p : Prop) (a b : Int) :=
  (p → (Sign a ∧ b = 0) ∨ (a = 0 ∧ Sign b)) ∧ (¬p → a = 0 ∧ b = 0)

theorem Duel.scale {p : Prop} {a b s t : Int} (e : Duel p a b)
    (hs : Sign s) (ht : Sign t) : Duel p (s*a) (t*b) := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
    simp [Duel, Sign] at * <;> grind

namespace Split

def select (a b c d : Mat α) : Mat (J × α) :=
  D₀₀ ⊗ a + D₀₁ ⊗ b + D₁₀ ⊗ c + D₁₁ ⊗ d

theorem select_mul (a b c d e f g h : Mat α) :
    select a b c d * (select e f g h)ᵀ =
      E₀₀ ⊗ (a * eᵀ + b * fᵀ) + E₀₁ ⊗ (a * gᵀ + b * hᵀ) +
      E₁₀ ⊗ (c * eᵀ + d * fᵀ) + E₁₁ ⊗ (c * gᵀ + d * hᵀ) := by
  simp only [select,tr_add,tr_tensor,add_mul,mul_add,tensor_mul,tensor_add,
    z₀₀,z₀₁,z₁₀,z₁₁,flip_zero z₀₀,flip_zero z₀₁,flip_zero z₁₀,flip_zero z₁₁,
    e₀₀,e₀₁,e₁₀,e₁₁,zero_tensor,zero_add,add_zero]
  ext i j; simp only [E₀₀,E₀₁,E₁₀,E₁₁,add_at]; omega

theorem select_duel (a b c d : Mat α) {p : Prop} {x y : α}
    (ha : Duel p (a x y) (a y x)) (hb : Duel p (b x y) (b y x))
    (hc : Duel p (c x y) (c y x)) (hd : Duel p (d x y) (d y x)) (i j : J) :
    Duel p (select a b c d (i,x) (j,y)) (select a b c d (j,y) (i,x)) := by
  simp only [select,add_at,tensor_at]
  rcases support i j with ⟨s,t,r,w,s',t',r',w'⟩ | ⟨s,t,r,w,s',t',r',w'⟩ |
    ⟨s,t,r,w,s',t',r',w'⟩ | ⟨s,t,r,w,s',t',r',w'⟩
  · simpa [t,r,w,t',r',w'] using ha.scale s s'
  · simpa [s,r,w,s',r',w'] using hb.scale t t'
  · simpa [s,t,w,s',t',w'] using hc.scale r r'
  · simpa [s,t,r,s',t',r'] using hd.scale w w'

end Split
end Skew
