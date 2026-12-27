import FJ.Combinatorics.HadamardOrders.ReverseColour
import FJ.Combinatorics.HadamardOrders.SwapSide

/-! A colour selector on pairs of bits for which transposing the
auxiliary position reverses the selected ordered pair. -/
namespace Skew.Opposite
open Split Growth Poly Index
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false

variable {ι κ α β : Type} [Index ι] [Index κ] [Index α] [Index β]
  [DecidableEq α] [DecidableEq β] {k l p : Nat} {r s : Int}

def Mirrors (A : Masks ι α k r) := ∀ x y, ∃ i j, ∀ u v,
    On (u = i ∧ v = j) (A.B u v x y) ∧ On (u = j ∧ v = i) (A.B u v y x)

def twoBits := twist (colour.product reverseColour)

theorem two_mirror : Mirrors twoBits := by
  intro x y
  obtain ⟨i,l,g⟩ := chosen x.1 y.2
  obtain ⟨k,j,h⟩ := chosen y.1 x.2
  refine ⟨(i,j),(k,l),fun ⟨a,b⟩ ⟨c,f⟩ => ?_⟩
  constructor
  · exact ((g a f).mul (h c b)).change (by simp; grind)
  · exact ((h a f).mul (g c b)).change (by simp; grind)

theorem Mirrors.product {A : Masks ι α k r} {B : Masks κ β l s}
    (a : Mirrors A) (b : Mirrors B) : Mirrors (A.product B) := by
  intro x y
  obtain ⟨i,j,g⟩ := a x.1 y.1
  obtain ⟨u,v,h⟩ := b x.2 y.2
  refine ⟨(i,u),(j,v),fun ⟨c,d⟩ ⟨e,f⟩ => ?_⟩
  constructor
  · exact ((g c e).1.mul (h d f).1).change (by simp; grind)
  · exact ((g c e).2.mul (h d f).2).change (by simp; grind)

theorem Mirrors.rename {A : Masks ι α k r} (a : Mirrors A)
    (e : κ → ι) (h : ∀ y, ∃ x, ∀ t, e t = y ↔ t = x) : Mirrors (A.reindex e h) := by
  intro x y
  obtain ⟨i,j,g⟩ := a x y
  obtain ⟨b,w⟩ := h i
  obtain ⟨c,z⟩ := h j
  exact ⟨b,c,fun u v =>
    ⟨(g (e u) (e v)).1.change (by rw [w,z]),(g (e u) (e v)).2.change (by rw [z,w])⟩⟩

def HasMirror (p k : Nat) (r : Int) : Prop :=
  ∃ (α : Type) (ix : Index α) (de : DecidableEq α) (A : @Masks (Bits (2*p)) α _ ix de k r),
    @Mirrors _ _ _ ix de _ _ A

def single : Base (Fin 1) 1 where
  H := 0
  T := 1
  card := rfl
  ht := by ext; simp
  tt := tr_one
  anti := by unfold Anti; ext; simp
  hsq := by unfold Square; ext; simp
  tsq := sq_one
  hs := by intro i j; simp [On,Subsingleton.elim i j]
  ts := by intro i j; simp [Sign,Subsingleton.elim i j]

def trivialMasks : Masks (Bits 0) (Fin 1) 1 1 where
  L := single
  R := single
  B _ _ := 1
  E _ _ := 1
  link _ _ := by
    constructor
    · simp [single]; ext; simp
    · rfl
  same := by simp
  diff := by intro i j u v ne; cases j; cases v; contradiction
  norm := by
    ext i j
    change sum [()] (fun _ => (1 : Mat (Fin 1)) i j) = _
    simp [sum]

theorem start_mirror : HasMirror 0 1 1 := by
  refine ⟨Fin 1,_,_,trivialMasks,fun x y => ⟨(),(),fun u v => ?_⟩⟩
  cases u; cases v
  rw [Subsingleton.elim x y]
  simp [trivialMasks,On,Sign]
  rfl

def splitPair (n : Nat) : Bits (n+2) → (Bool × Bool) × Bits n :=
  fun x => ((x.1,x.2.1),x.2.2)

theorem splitPair_bij (n : Nat) (y : (Bool × Bool) × Bits n) :
    ∃ x, ∀ t, splitPair n t = y ↔ t = x := by
  rcases y with ⟨⟨a,b⟩,i⟩
  refine ⟨(a,b,i), fun ⟨c,d,j⟩ => ?_⟩
  change ((c,d),j) = ((a,b),i) ↔ ((c,d,j) : Bool × Bool × Bits n) = (a,b,i)
  simp [and_assoc]

theorem HasMirror.step (h : HasMirror p k r) : HasMirror (p+1) (1024*k) (256*r) := by
  obtain ⟨α,ix,de,A,g⟩ := h
  letI : Index α := ix
  letI : DecidableEq α := de
  refine ⟨(J × J) × α,_,_,_,(two_mirror.product g).rename (splitPair (2*p)) (splitPair_bij _)⟩

theorem mirrors (p : Nat) : HasMirror p (2^(10*p)) (2^(8*p)) := by
  induction p with
  | zero => exact start_mirror
  | succ p ih =>
    rw [show 10*(p+1) = 10+10*p by omega,show 8*(p+1) = 8+8*p by omega,
        Nat.pow_add,Int.pow_add]
    exact ih.step

end Skew.Opposite
