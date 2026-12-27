import FJ.Combinatorics.HadamardOrders.Sewing
import FJ.Combinatorics.HadamardOrders.FrameChoice

/-! Extend pieces by zero on the sites outside their placements. -/
namespace Skew.Fitting
open Quartic Extension Band Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α σ : Type} [Index α] [DecidableEq α] [Index σ] [DecidableEq σ]
  {n : Nat} {s : Int} {E : α → α → Prop} {M N : Mat (Place α n)}

def expandMap (f : Embedding α σ) (n : Nat) :=
  withMore (withMore f Tag) (Word n)

def edge (f : Embedding α σ) (E : α → α → Prop) (x y : σ) :=
  ∃ i j, f.loc i = x ∧ f.loc j = y ∧ E i j

theorem on_edge (f : Embedding α σ) (E : α → α → Prop) (i j : α) :
    edge f E (f.loc i) (f.loc j) ↔ E i j := by
  constructor
  · rintro ⟨a,b,u,v,t⟩
    rwa [← f.inj a i u,← f.inj b j v]
  · exact fun h => ⟨i,j,rfl,rfl,h⟩

noncomputable def fill (f : Embedding α σ) (M : Mat (Place α n)) :=
  pad (expandMap f n) M

theorem within (f : Embedding α σ) (n : Nat) (i : Place σ n) :
    In (expandMap f n) i ↔ In f i.1.1 := by rw [expandMap,in_more,in_more]

theorem read_inside (f : Embedding α σ) (M : Mat (Place α n)) (x y : α) (a b : Tag) :
    read (fill f M) (f.loc x,a) (f.loc y,b) = read M (x,a) (y,b) := by
  funext i j
  exact pad_at (expandMap f n) M ((x,a),i) ((y,b),j)

theorem read_outside (f : Embedding α σ) (M : Mat (Place α n)) (x y : σ × Tag)
    (e : ¬(In f x.1 ∧ In f y.1)) (i j : Word n) : read (fill f M) x y i j = 0 := by
  apply Classical.byContradiction; intro ne
  obtain ⟨h,k⟩ := pad_active (expandMap f n) M (x,i) (y,j) ne
  exact e ⟨(within _ _ _).mp h,(within _ _ _).mp k⟩

theorem fill_pair (f : Embedding α σ) (h : Tile E M N s) (x y : σ × Tag) :
    Opposed (edge f E x.1 y.1) (read (fill f M) x y) (read (fill f N) x y)
      (read (fill f M) y x) (read (fill f N) y x) := by
  by_cases e : In f x.1 ∧ In f y.1
  · obtain ⟨x,a⟩ := x
    obtain ⟨y,b⟩ := y
    change In f x ∧ In f y at e
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := e
    simp only [on_edge,read_inside]
    exact h.pair (i,a) (j,b)
  · have g : ¬edge f E x.1 y.1 := by
      rintro ⟨i,j,u,v,_⟩
      exact e ⟨⟨i,u⟩,⟨j,v⟩⟩
    have d : ¬(In f y.1 ∧ In f x.1) := fun r => e r.symm
    exact ⟨1,.inl rfl,absent g (read_outside f M x y e) (read_outside f N x y e),
      absent g (read_outside f M y x d) (read_outside f N y x d)⟩

theorem all_zero {q : Prop} {U V W Z : Small n} (g : Opposed q U V W Z) (h : ¬q) :
    ∀ i j, U i j = 0 ∧ V i j = 0 ∧ W i j = 0 ∧ Z i j = 0 := by
  obtain ⟨_,_,⟨⟨_,d⟩,v⟩,⟨⟨_,e⟩,z⟩⟩ := g
  intro i j
  rw [v,z,(d i j).2 (by simp [h]),(e i j).2 (by simp [h])]
  simp

end Skew.Fitting
