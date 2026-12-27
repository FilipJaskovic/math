import FJ.Combinatorics.HadamardOrders.PieceSigns
import FJ.Combinatorics.HadamardOrders.Numbering
import FJ.Combinatorics.HadamardOrders.TriStep

/-! A common interface for an ordinary and a doubled piece. -/
namespace Skew.Quartic
open Poly Band Numbering
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β σ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index σ] [DecidableEq σ] {n r : Nat} {s : Bool} {f : α → α} {w : α → Bool}
  {a b : α → α → Phase} {adj : β → β → Prop} {S X Y : Mat β} {t : Int}

abbrev Place (σ : Type) (n : Nat) := (σ × Tag) × Word n

def read (M : Mat (Place σ n)) (x y : σ × Tag) : Small n :=
  fun i j => M (x,i) (y,j)

structure Tile (E : σ → σ → Prop) (M N : Mat (Place σ n)) (u : Int) : Prop where
  left : Norm M u
  right : Norm N u
  pair : ∀ x y, Opposed (E x.1 y.1) (read M x y) (read N x y) (read M y x) (read N y x)

def layout (v : Place (Bool × β × α) n) : Bool × Row β α n :=
  (v.1.1.1,address v.1.1.2 v.1.2 v.2)

theorem layout_unique : Unique (layout (β:=β) (α:=α) (n:=n)) := by
  let g (x : Bool × Row β α n) : Place (Bool × β × α) n :=
    (((x.1,x.2.1.1.1,x.2.1.1.2.1),x.2.1.1.2.2,x.2.2.1 ^^ x.2.1.2),x.2.1.2,x.2.2.2)
  apply Unique.inv _ g
  · intro x; simp [g,layout,address,mark,cell]
  · intro x; simp [g,layout,address,mark,cell]

theorem tile (c : Cube.Data adj S X Y t) (u : Ratios false a) (v : Ratios true b)
    (q : Rotation false a f w) (q' : Rotation true b f w)
    (k : singleTime r f) (p : Labelled n r) :
    ∃ M N : Mat (Place (Bool × β × α) n), Tile (covers adj r f) M N
      (32*((t+1)*(size α:Int)+r-1)) := by
  obtain ⟨V,g,o⟩ := p
  refine ⟨_,_,Numbering.norm (layout_unique (n:=n)) (label_norm c u q g.dec),
    Numbering.norm layout_unique (label_norm c v q' g.dec),?_⟩
  intro x y
  exact signs c u v k o w x.1 y.1 x.2 y.2

def across (E : σ → σ → Prop) (x y : Bool × σ) : Prop :=
  if x.1 = y.1 then False else if x.1 then E y.2 x.2 else E x.2 y.2

def relayout (v : Place (Bool × σ) n) : Bool × Place σ n :=
  (v.1.1.1,(v.1.1.2,v.1.2),v.2)

theorem relayout_unique : Unique (relayout (σ:=σ) (n:=n)) := by
  apply Unique.inv _ (fun x => (((x.1,x.2.1.1),x.2.1.2),x.2.2))
  · intro; rfl
  · intro; rfl

theorem Tile.twice {E : σ → σ → Prop} {M N : Mat (Place σ n)} {u : Int}
    (h : Tile E M N u) :
    Tile (across E) (Poly.change relayout (doubled 1 M)) (Poly.change relayout (doubled (-1) N)) u := by
  refine ⟨Numbering.norm relayout_unique (double_norm h.left (by decide)),
    Numbering.norm relayout_unique (double_norm h.right (by decide)),?_⟩
  have one : 1 •ₘ Mᵀ = Mᵀ := by ext; simp
  have neg : (-1) •ₘ Nᵀ = -Nᵀ := by ext; simp
  have diag : Opposed False (n:=n) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) :=
    ⟨1,.inl rfl,absent id (fun _ _ => rfl) (fun _ _ => rfl),
      absent id (fun _ _ => rfl) (fun _ _ => rfl)⟩
  have band (x y : σ × Tag) : Opposed (E x.1 y.1) (read M x y) (read N x y)
      (read Mᵀ y x) (read (-Nᵀ) y x) := by
    obtain ⟨e,i,j,_⟩ := h.pair x y
    exact ⟨e,i,j,j.transpose.neg_second⟩
  rintro ⟨⟨d,x⟩,i⟩ ⟨⟨e,y⟩,j⟩
  cases d <;> cases e <;> simp only [across,doubled,one,neg]
  · exact diag
  · exact band (x,i) (y,j)
  · exact reversed (band (y,j) (x,i))
  · exact diag

variable {L : Nat}

theorem from_rules {c₀ : Bool} {a b : Fin L → Fin L → Phase} {w : Fin L → Bool}
    (c : Cube.Data adj S X Y t) (u : Ratios false a) (v : Ratios true b)
    (q : Rotation false a next w) (q' : Rotation true b next w)
    (k : r ≤ L) (p : Derives c₀ (n+1) r) :
    ∃ M N : Mat (Place (Bool × β × Fin L) n),
      Tile (covers adj r next) M N (32*((t+1)*L+r-1)) ∧
      Tile (across (covers adj r next)) (Poly.change relayout (doubled 1 M))
        (Poly.change relayout (doubled (-1) N)) (32*((t+1)*L+r-1)) := by
  obtain ⟨j,h,_,g⟩ := p.labelled
  have z : j = n := by omega
  subst j
  obtain ⟨M,N,y⟩ := tile c u v q q' (cycle_simple k) g
  rw [size_fin] at y
  exact ⟨M,N,y,y.twice⟩

end Skew.Quartic
