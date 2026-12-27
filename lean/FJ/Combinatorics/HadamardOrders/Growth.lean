import FJ.Combinatorics.HadamardOrders.GrowthStart
import FJ.Combinatorics.HadamardOrders.ColourMask

/-! Appending a bit costs a factor sixteen, independently of the
triangular permutation of the earlier bits. -/
namespace Skew.Growth
open Split Poly Tree Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
variable {n k : Nat} {r : Int} {α : Type} [Index α] [DecidableEq α]

def Picks (n : Nat) (A : Masks (Bits n) α k r) :=
  ∀ (t : Tree n) (x y : α), ∃ i, ∀ j,
    On (j = i) (A.B j (act n t j) x y)

def Has (n k : Nat) : Prop :=
  ∃ (α : Type) (ix : Index α) (de : DecidableEq α) (r : Int),
    r = k ∧ ∃ A : @Masks (Bits n) α _ ix de k r,
      @Picks k r α ix de n A ∧ Nonempty (@Prepared α (Bits n) ix de _ k r A)

def Prepared.reindex {ι κ : Type} [Index ι] [Index κ] {A : Masks ι α k r}
    (D : Prepared A) (e : κ → ι) (h : ∀ y, ∃ x, ∀ t, e t = y ↔ t = x) :
    Prepared (A.reindex e h) where
  left := D.left
  right := D.right
  row i j := D.row (e i) (e j)
  col i j := D.col (e i) (e j)
  both i j := D.both (e i) (e j)
  eqRow i j := D.eqRow (e i) (e j)
  eqCol i j := D.eqCol (e i) (e j)
  eqBoth i j := D.eqBoth (e i) (e j)
  signs i j := D.signs (e i) (e j)

def unsnoc (n : Nat) (x : Bits (n+1)) : Bits n × Bool :=
  ((splitBit n x).2,(splitBit n x).1)

theorem unsnoc_last (x : Bits n) (a : Bool) : unsnoc n (lastBit n x a) = (x,a) := by
  simp [unsnoc,split_last]

theorem unsnoc_unique (n : Nat) (y : Bits n × Bool) :
    ∃ x, ∀ t, unsnoc n t = y ↔ t = x := by
  rcases y with ⟨i,s⟩
  refine ⟨lastBit n i s, fun t => ?_⟩
  constructor
  · intro h
    have e := congrArg (fun z => lastBit n z.1 z.2) h
    exact (last_split n t).symm.trans e
  · rintro rfl; exact unsnoc_last _ _

def origin : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,origin n)

theorem initial : Has 0 2 := by
  refine ⟨Bool,_,_,2,rfl,empty,fun _ x y => ⟨(),fun i => ?_⟩,⟨start⟩⟩
  cases i; exact ⟨fun _ => firstFrame.ts x y, fun h => (h rfl).elim⟩

theorem Has.step (h : Has n k) : Has (n+1) (16*k) := by
  obtain ⟨α,ix,de,r,hr,A,p,⟨D⟩⟩ := h
  letI : Index α := ix
  letI : DecidableEq α := de
  let z := origin n
  refine ⟨F × α,_,_,16*r,by simp [hr],(D.grow z).reindex (unsnoc n) (unsnoc_unique n),
    ?_,⟨(D.next z).reindex (unsnoc n) (unsnoc_unique n)⟩⟩
  intro t x y
  obtain ⟨q,e,he⟩ := decompose n t
  obtain ⟨i,w⟩ := p q x.2 y.2
  obtain ⟨s,v⟩ := D.pick_second i (act n q i) (e i) x y ((w i).1 rfl)
  refine ⟨lastBit n i s, fun u => ?_⟩
  rw [← last_split n u]
  generalize (splitBit n u).2 = j
  generalize (splitBit n u).1 = a
  simp only [Masks.reindex,Prepared.grow,he,unsnoc_last,last_iff]
  by_cases b : j = i
  · subst j; exact (v a).change (by simp [eq_comm])
  · exact ⟨fun e => (b e.2.symm).elim,fun _ => D.no_second _ _ _ _ x y ((w j).2 b)⟩

theorem supply (n : Nat) : Has n (2^(4*n+1)) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [show 4*(n+1)+1 = 4+(4*n+1) by omega,Nat.pow_add]
    exact ih.step

end Skew.Growth
