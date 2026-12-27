import FJ.Combinatorics.HadamardOrders.SparseIncidence

/-! Connect the explicit cube and both kinds of label to the
partition theorem. The site sets of the local pieces can be
numbered in any order. -/
namespace Skew.Cube
open Index

def Slots : Nat → Type
  | 0 => Fin 1
  | d+1 => Four × Slots d

@[instance_reducible] def listSlots : (d : Nat) → Index (Slots d)
  | 0 => inferInstanceAs (Index (Fin 1))
  | d+1 =>
      letI : Index (Slots d) := listSlots d
      inferInstanceAs (Index (Four × Slots d))

@[instance_reducible] def eqSlots : (d : Nat) → DecidableEq (Slots d)
  | 0 => inferInstanceAs (DecidableEq (Fin 1))
  | d+1 =>
      letI : DecidableEq (Slots d) := eqSlots d
      inferInstanceAs (DecidableEq (Four × Slots d))

attribute [instance] listSlots eqSlots

def neighbours : (d : Nat) → Slots d → Slots d → Prop
  | 0 => fun _ _ => False
  | d+1 => edge (neighbours d)

theorem layout (d : Nat) :
    size (Slots d) = 4^d ∧ ∃ S X Y : Mat (Slots d), Data (neighbours d) S X Y (2*d) := by
  induction d with
  | zero => exact ⟨rfl,0,0,0,by simp; exact empty⟩
  | succ d ih =>
    obtain ⟨e,A,B,C,h⟩ := ih
    refine ⟨?_,step J A,step F B,step R C,?_⟩
    · change size (Four × Slots d) = _
      simp [Four,e,Nat.pow_succ,Nat.mul_comm]
    · simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      exact extend h

end Skew.Cube

namespace Skew.Quartic
open Index Poly Band Numbering
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] {n v : Nat} {s : Int} {E : α → α → Prop}
  {F : β → β → Prop}

def layoutIs (E : α → α → Prop) (F : β → β → Prop) :=
  ∃ e : α → β, Unique e ∧ ∀ x y, E x y ↔ F (e x) (e y)

def onPlace (e : α → β) (x : Place α n) : Place β n :=
  ((e x.1.1,x.1.2),x.2)

theorem onPlace_unique {e : α → β} (u : Unique e) :
    Unique (onPlace (n:=n) e) := by
  rintro ⟨⟨j,y⟩,v⟩
  obtain ⟨i,g⟩ := u j
  exact ⟨((i,y),v),fun x => by simp [onPlace,g,Prod.ext_iff]⟩

theorem Tile.renumber {M N : Mat (Place β n)}
    (z : Tile F M N s) (h : layoutIs E F) :
    ∃ U V : Mat (Place α n), Tile E U V s := by
  obtain ⟨e,u,f⟩ := h
  refine ⟨_,_,Numbering.norm (onPlace_unique u) z.left,
    Numbering.norm (onPlace_unique u) z.right,?_⟩
  intro i j
  rw [f]
  exact z.pair (e i.1,i.2) (e j.1,j.2)

/-- The only character hypotheses are the projective ratios and the
cyclic transformation law for each of the two characters. -/
def CharacterData (L : Nat) :=
  ∃ a b : Fin L → Fin L → Phase, Ratios false a ∧ Ratios true b ∧
   Rotation false a next (fun x => decide (x.val+1=L)) ∧
   Rotation true b next (fun x => decide (x.val+1=L))

def Roster (v n : Nat) (E : α → α → Prop) :=
  ∃ (d L r : Nat) (p : Bool), (2*d+1)*L+r = v ∧ r ≤ L ∧
    CharacterData L ∧ Derives p (n+1) r ∧
    (layoutIs E (covers (Cube.neighbours d) r (next (L:=L))) ∨
     layoutIs E (across (covers (Cube.neighbours d) r (next (L:=L)))))

theorem Roster.tiles (h : Roster v n E) :
    ∃ M N : Mat (Place α n), Tile E M N (32*((v:Int)-1)) := by
  obtain ⟨d,L,r,p,rfl,l,⟨a,b,c,g,u,w⟩,z,t⟩ := h
  obtain ⟨_,S,X,Y,q⟩ := Cube.layout d
  obtain ⟨M,N,f,k⟩ := from_rules q c g u w l z
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  rcases t with h|h
  · exact f.renumber h
  · exact k.renumber h

end Skew.Quartic

namespace Skew.Fitting
open Quartic Extension
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option synthInstance.maxSize 512

/-- A partition of the graph of distinct physical vertices by
the named pieces gives the claimed amicable order. -/
theorem from_roster {β : Type} [Index β] [DecidableEq β]
    {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
    {n v k : Nat} {E : ∀ b, D b → D b → Prop}
    {f : ∀ b, Embedding (D b) (Site (Bits k) v)}
    (odd : v % 2 = 1) (v0 : 1 < v) (d : partition unequal f E)
    (a : ∀ i, Roster v n (E i)) :
    Amicable (16*(2^(10*(k+3))*2^(4*(n+1)+1))*v) :=
  sparse_order (h:=v/2) (by omega) v0 d (fun i => (a i).tiles)

end Skew.Fitting
