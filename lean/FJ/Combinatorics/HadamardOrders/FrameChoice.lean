import FJ.Combinatorics.HadamardOrders.Extension
import FJ.Combinatorics.HadamardOrders.SymmetricBlocks

/-! Any listing of the incident pieces by words of length k
gives a suitable Walsh frame. -/
namespace Skew.Fitting
open Index Extension Band Numbering
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ]

noncomputable def localValue (f : Embedding κ β) (W : Mat κ) (i : κ) (b : β) :=
  if h : In f b then W i (val f b h) else 0

def Listing (κ : Type) (p : α → β → Bool) :=
  ∀ x, ∃ f : Embedding κ β, ∀ b, p x b = true ↔ In f b

theorem make_frames {p : α → β → Bool} (q : Listing κ p)
    {W : Mat κ} (g : Norm W (size κ)) (d : ∀ i j, Sign (W i j)) :
    ∃ L : LocalFrames.Frame α κ β, LocalFrames.Local p L := by
  let f (x : α) := Classical.choose (q x)
  have e (x : α) (b : β) : p x b = true ↔ In (f x) b := Classical.choose_spec (q x) b
  let L : LocalFrames.Frame α κ β := fun x => localValue (f x) W
  have a (x : α) (i j : κ) : L x i ((f x).loc j) = W i j := by
    simp [L,localValue,member,at_val]
  have z (x : α) (i : κ) (b : β) (h : ¬ In (f x) b) : L x i b = 0 := by
    simp [L,localValue,h]
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x i b h
    obtain ⟨j,rfl⟩ := (e x b).mp h
    rw [a]; exact d i j
  · intro x i b h
    exact z x i b (by rw [← e,h]; decide)
  · intro x b c
    by_cases h : In (f x) b
    · by_cases k : In (f x) c
      · obtain ⟨i,rfl⟩ := h
        obtain ⟨j,rfl⟩ := k
        simp only [a,e,member,if_true]
        change (Wᵀ*W) i j = _
        rw [g.cols]
        have v : (f x).loc i = (f x).loc j ↔ i = j := ⟨(f x).inj i j,congrArg _⟩
        by_cases y : i = j <;> simp [v,y]
      · have ne : b ≠ c := by intro u; exact k (u ▸ h)
        rw [if_neg ne]; apply sum_vanish; intro i; simp [z _ _ c k]
    · simp only [e,if_neg h,ite_self]
      apply sum_vanish; intro i; simp [z _ _ b h]
  · intro x i j
    rw [sum_in (f x)]
    · simp only [a]
      change (W*Wᵀ) i j = _
      rw [g.rows]
      by_cases h : i = j <;> simp [h]
    · intro b h; simp [z _ _ b h]

theorem walsh_frames {k : Nat} {p : α → β → Bool} (q : Listing (Bits k) p) :
    ∃ L : LocalFrames.Frame α (Bits k) β, LocalFrames.Local p L := by
  obtain ⟨W,t,g,d⟩ := Sym.walsh_exists k
  apply make_frames q _ d
  rw [bit_count,Int.natCast_pow,show ((2:Nat):Int) = 2 by rfl]
  constructor <;> rw [t,g]

end Skew.Fitting
