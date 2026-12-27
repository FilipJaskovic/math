import FJ.Combinatorics.MaximalDeterminants.Affine

/-!
Finite fields of characteristic two. Nonzero multiplication is a permutation.
We retain the listing, so that counting arguments require no ambient
finite-set library.
-/

namespace FJ.MaxDet

class BinaryField (α : Type) extends Add α, Mul α, Zero α, OfNat α 1 where
  elements : List α
  nodup : elements.Nodup
  mem : ∀ i, i ∈ elements
  distinct : (0 : α) ≠ 1
  add_zero : ∀ a : α, a+0 = a
  add_self : ∀ a : α, a+a = 0
  add_comm : ∀ a b : α, a+b = b+a
  add_assoc : ∀ a b c : α, a+b+c = a+(b+c)
  mul_one : ∀ a : α, a*1 = a
  mul_zero : ∀ a : α, a*0 = 0
  mul_comm : ∀ a b : α, a*b = b*a
  mul_assoc : ∀ a b c : α, a*b*c = a*(b*c)
  distrib : ∀ a b c : α, a*(b+c) = a*b+a*c
  domain : ∀ a b : α, a*b = 0 → a = 0 ∨ b = 0

namespace BinaryField

variable {α : Type} [BinaryField α]

def listing (α : Type) [BinaryField α] : List α := elements

instance : Std.Associative (α := α) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := α) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := α) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := α) (· * ·) := ⟨mul_comm⟩

theorem zero_add (x : α) : 0+x = x := by rw [add_comm,add_zero]
theorem one_mul (x : α) : 1*x = x := by rw [mul_comm,mul_one]
theorem zero_mul (x : α) : 0*x = 0 := by rw [mul_comm,mul_zero]
theorem right_distrib (x y z : α) : (x+y)*z = x*z+y*z := by
  rw [mul_comm,distrib,mul_comm z,mul_comm z]

theorem undo (x y : α) : x+(x+y) = y := by rw [← add_assoc,add_self,zero_add]

theorem cancel {x y z : α} (e : x+y = x+z) : y = z := by
  rw [← undo x y,← undo x z,e]

theorem sum_zero {x y : α} : x+y = 0 ↔ x = y := by
  constructor
  · intro e; exact (cancel (e.trans (add_self x).symm)).symm
  · rintro rfl; exact add_self _

theorem cancel_mul {x y z : α} (h : x ≠ 0) (e : x*y = x*z) : y = z := by
  apply sum_zero.mp
  apply (domain x _ _).resolve_left h
  rw [distrib,e,add_self]

theorem permute (f : α → α) (h : ∀ i j, f i = f j → i = j) :
    ((listing α).map f).Perm (listing α) :=
  perm_of_len (nodup_map h nodup) (fun _ _ => mem _) (List.length_map _)

theorem divide {x : α} (h : x ≠ 0) (y : α) : ∃ t, x*t = y := by
  have p := permute (fun t => x*t) (fun _ _ => cancel_mul h)
  obtain ⟨u,_,e⟩ := List.mem_map.mp (p.mem_iff.mpr (mem y))
  exact ⟨u,e⟩

/-- The Artin–Schreier map has two equal values, so it misses a point. -/
theorem parameter (α : Type) [BinaryField α] : ∃ c : α, ∀ x : α, x*x+x ≠ c := by
  classical
  apply Classical.byContradiction; intro g
  let f := fun x : α => x*x+x
  have sub : listing α ⊆ (listing α).map f := by
    intro x _
    apply Classical.byContradiction; intro b
    exact g ⟨x,fun t e => b (List.mem_map.mpr ⟨t,mem t,e⟩)⟩
  have p := perm_of_len nodup sub (List.length_map _).symm
  have a := (List.perm_cons_erase (l := listing α) (mem 0)).map f
  have b := a.nodup (p.nodup nodup)
  rw [List.map_cons] at b
  apply (List.nodup_cons.mp b).1
  exact List.mem_map.mpr ⟨1,(List.mem_erase_of_ne (Ne.symm distinct)).mpr (mem _),
    by simp only [f,mul_one,add_self,mul_zero]⟩

end BinaryField

end FJ.MaxDet
