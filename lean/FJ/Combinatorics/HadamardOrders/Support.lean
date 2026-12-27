import FJ.Combinatorics.HadamardOrders.Algebra
import FJ.Combinatorics.HadamardOrders.Cycle
namespace Skew

/-- A sign exactly on the prescribed support, zero elsewhere. -/
def On (p : Prop) (a : Int) := (p → Sign a) ∧ (¬p → a = 0)

variable {p q r : Prop} {a b : Int}
theorem On.change (h : On p a) (e : p ↔ q) : On q a := by rwa [← e]
theorem On.neg (h : On p a) : On p (-a) := by unfold On Sign at *; grind
theorem On.scale (h : On p a) (g : Sign b) : On p (b * a) := by
  unfold Sign at g; rcases g with e|e
  · simpa [e] using h
  · simpa [e] using h.neg
theorem On.mul (h : On p a) (g : On q b) : On (p ∧ q) (a*b) := by
  by_cases e : p
  · simpa [e] using g.scale (h.1 e)
  · simp [On,e,h.2 e]
theorem On.add (h : On p a) (g : On q b) (d : ¬(p ∧ q)) : On (p ∨ q) (a+b) := by
  by_cases e : p
  · have f : ¬q := fun z => d ⟨e,z⟩
    simpa [f,g.2 f] using h
  · simpa [e,h.2 e] using g

theorem on_one {α : Type} [DecidableEq α] [Index α] (i j : α) :
    On (i = j) ((1 : Mat α) i j) := by
  by_cases e : i = j <;> simp [e, On, Sign]
theorem on_K (i j : F) : On (i ≠ j) (K i j) :=
  ⟨signK i j, by simp; intro e; rw [e,diagK]⟩

variable {α : Type} [Index α] [DecidableEq α] {v n : Nat}
def near (n : Nat) (i j : Fin v) := delta i j ≤ n ∨ delta j i ≤ n

theorem on_kstep {x y : α} {u w : Fin v} (i j : F)
    (h : On (u = w ∧ x ≠ y) a) (e : x = y → u = w) :
    On (u = w ∧ (i,x) ≠ (j,y)) (R i j * a + K i j * (1 : Mat α) x y)
    := by
  apply On.change ((h.scale (signR i j)).add ((on_K i j).mul (on_one x y)) (by grind))
  grind

omit [Index α] [DecidableEq α] in
theorem on_pair {x y : α} {u w : Fin v} (i j : F) (T : Mat α)
    (h : 2*(n+1) < v)
    (f : On (delta u w = n+1) (T x y)) (g : On (delta w u = n+1) (T y x)) :
    On (delta u w = n+1 ∨ delta w u = n+1) (plus T (i,x) (j,y)) ∧
    On (delta u w = n+1 ∨ delta w u = n+1) (minus T (i,x) (j,y)) := by
  have d : ¬(delta u w = n+1 ∧ delta w u = n+1) := by
    by_cases e : u = w
    · have := delta_bounds u w; omega
    · have := delta_flip u w e; omega
  have s := f.scale (signC i j)
  have t := g.scale (signC j i)
  exact ⟨s.add t d, s.add t.neg d⟩

theorem on_extend {u w : Fin v} (h : 2*(n+1) < v)
    (f : On (near n u w ∧ p) a)
    (g : On (delta u w = n+1 ∨ delta w u = n+1) b)
    (e : u ≠ w → p) :
    On (near (n+1) u w ∧ p) (a+b) := by
  have d := delta_bounds u w
  have c := delta_bounds w u
  have z : u ≠ w → delta u w + delta w u = v := delta_flip u w
  apply On.change (f.add g ?_)
  all_goals unfold near; by_cases t : u = w
  all_goals by_cases s : p <;> simp [s] <;> grind

end Skew
