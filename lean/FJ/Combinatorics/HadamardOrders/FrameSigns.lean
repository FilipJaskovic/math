import FJ.Combinatorics.HadamardOrders.Tiles
import FJ.Combinatorics.HadamardOrders.Opposite

/-! A common local frame for both choices of character preserves
the whole triangular support and the relative sign on that block. -/
namespace Skew.Fitting
open Quartic Index Poly
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512

variable {α β κ σ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] [Index σ] [DecidableEq σ]
  {n : Nat} {s : Int}

structure Weighted (p : α → β → Bool) (A : β → Mat α) (s : Int) : Prop where
  active : ∀ b i j, A b i j ≠ 0 → p i b = true ∧ p j b = true
  rows : ∀ b i j, sum elems (fun k => A b i k * A b j k) =
    if i = j then (if p i b then s else 0) else 0

def quiet (A : β → Mat (Place σ n)) (b : β) (x y : σ × Tag) :=
  ∀ c, c ≠ b → ∀ i j, read (A c) x y i j = 0

structure Board (p : Place σ n → β → Bool) (A B : β → Mat (Place σ n))
    (s : Int) (E : σ → σ → Prop) : Prop where
  left : Weighted p A s
  right : Weighted p B s
  cover : ∀ x y, ∃ b, Opposed (E x.1 y.1) (read (A b) x y) (read (B b) x y)
      (read (A b) y x) (read (B b) y x) ∧
    quiet A b x y ∧ quiet A b y x ∧ quiet B b x y ∧ quiet B b y x

variable {p : Place σ n → β → Bool} {A B : β → Mat (Place σ n)}
  {E : σ → σ → Prop} {L : LocalFrames.Frame (Place σ n) κ β}

def seen (A : β → Mat (Place σ n)) (L : LocalFrames.Frame (Place σ n) κ β)
    (x y : σ × Tag) (a c : κ) : Small n :=
  fun i j => LocalFrames.glue L L A ((x,i),a) ((y,j),c)

theorem one_term {x y : σ × Tag} {b : β} (v : quiet A b x y) (a c : κ)
    (i j : Word n) :
    seen A L x y a c i j = L (x,i) a b * A b (x,i) (y,j) * L (y,j) c b := by
  apply sum_single elems nodup b (mem b)
  intro d ne
  have z : A d (x,i) (y,j) = 0 := v d ne i j
  simp [z]

theorem scale_sign {u v w : Int} {q : Prop} (d : On q v)
    (z : v ≠ 0 → Sign u ∧ Sign w) : On q (u*v*w) := by
  by_cases e : q
  · have g := d.1 e
    obtain ⟨i,j⟩ := z (by unfold Sign at g; omega)
    rw [Int.mul_comm (u*v)]
    exact (d.scale i).scale j
  · simp [On,e,d.2 e]

theorem seen_together {x y : σ × Tag} {b : β} {q : Prop} {e : Int}
    (l : LocalFrames.Local p L) (a : Weighted p A s)
    (z : quiet A b x y) (z' : quiet B b x y)
    (g : Together q e (read (A b) x y) (read (B b) x y)) (u v : κ) :
    Together q e (seen A L x y u v) (seen B L x y u v) := by
  obtain ⟨⟨t,r⟩,d⟩ := g
  refine ⟨⟨t,fun i j => ?_⟩,fun i j => ?_⟩
  · rw [one_term z]
    apply scale_sign (r i j)
    intro ne
    obtain ⟨o,h⟩ := a.active b (x,i) (y,j) ne
    exact ⟨l.sign _ _ _ o,l.sign _ _ _ h⟩
  · rw [one_term z',one_term z]
    have h : B b (x,i) (y,j) = e*A b (x,i) (y,j) := d i j
    rw [h]; grind

theorem seen_opposed (l : LocalFrames.Local p L) (g : Board p A B s E)
    (x y : σ × Tag) (u v : κ) :
    Opposed (E x.1 y.1) (seen A L x y u v) (seen B L x y u v)
      (seen A L y x v u) (seen B L y x v u) := by
  obtain ⟨b,⟨e,d,h,k⟩,ax,ay,bx,by'⟩ := g.cover x y
  exact ⟨e,d,seen_together l g.left ax bx h u v,seen_together l g.left ay by' k v u⟩

theorem seen_rows (l : LocalFrames.Local p L) (a : Weighted p A s) :
    LocalFrames.glue L L A * (LocalFrames.glue L L A)ᵀ =
      ((size κ:Int)*size κ*s) •ₘ 1 :=
  LocalFrames.gram_of_incidence l l a.active a.rows

end Skew.Fitting
