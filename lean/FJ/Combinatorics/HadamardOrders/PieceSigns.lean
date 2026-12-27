import FJ.Combinatorics.HadamardOrders.BandSigns

/-! Triangular support and opposite relative signs on every reversed
pair of label blocks of the seven-period construction. -/
namespace Skew.Quartic
open Poly Tree Band
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {r n : Nat} {s : Bool} {f : α → α} {w : α → Bool}
  {a b : α → α → Phase} {adj : β → β → Prop} {S X Y : Mat β} {t : Int}
  {p : Prop} {e : Int} {U W : Small n}

theorem Together.transpose (h : Together p e U W) :
    Together p e (fun x y => U y x) (fun x y => W y x) := by
  obtain ⟨⟨t,z⟩,q⟩ := h
  exact ⟨⟨inv _ t,fun x y => (z y x).change (and_congr_right fun _ => inverse _ _ _ _)⟩,
    fun x y => q y x⟩

theorem Together.neg_first (h : Together p e U W) :
    Together p (-e) (fun x y => -U x y) W := by
  obtain ⟨⟨t,z⟩,q⟩ := h
  exact ⟨⟨t,fun x y => (z x y).neg⟩,fun x y => by rw [q,Int.neg_mul_neg]⟩

theorem Together.neg_second (h : Together p e U W) :
    Together p (-e) U (fun x y => -W x y) :=
  ⟨h.1,fun x y => by simp only [h.2,Int.neg_mul]⟩

noncomputable def sameColour (b c : Bool) (x y : Word n) :=
  H x.1 y.1 * (1 : Mat (Word n)) (b ^^ x.1,x.2) (c ^^ y.1,y.2)

theorem colour_graph (n : Nat) (b c : Bool) :
    Tri (n+1) (sameColour (n:=n) b c) := by
  refine ⟨(b ^^ c,fun _ => idTree n),fun ⟨i,x⟩ ⟨j,y⟩ => ?_⟩
  have v : Sign (H i j) := by cases i <;> cases j <;> decide +kernel
  apply ((on_one ((b ^^ i,x) : Word n) (c ^^ j,y)).scale v).change
  change _ ↔ ((i ^^ (b ^^ c),act n (idTree n) x) : Word n) = (j,y)
  rw [identity]
  cases b <;> cases c <;> cases i <;> cases j <;> simp

theorem half_slice {M N : Mat (β × α × Colour)}
    {z z' : β × α} {x y : Tag}
    (a : On p (M (cell z x.1) (cell z' y.1)))
    (d : N (cell z x.1) (cell z' y.1) = e * M (cell z x.1) (cell z' y.1)) :
    Together p e (slice (liftHalf (Word n) M) z z' x y)
      (slice (liftHalf (Word n) N) z z' x y) := by
  obtain ⟨q,g⟩ := colour_graph n x.2 y.2
  refine ⟨⟨q,fun i j => ?_⟩,fun i j => ?_⟩
  · have u := a.mul (g i j)
    simpa only [sameColour,slice,liftHalf,address,mark,tensor_at,Int.mul_assoc] using u
  · simp only [slice,liftHalf,address,mark,tensor_at,d,Int.mul_assoc]

def Opposed (p : Prop) (A B C D : Small n) :=
  ∃ e : Int, Sign e ∧ Together p e A B ∧ Together p (-e) C D

theorem both_slices {M N : Mat (β × α × Colour)}
    {z z' : β × α} {x y : Tag}
    (c : FourSigns p (M (cell z x.1) (cell z' y.1)) (N (cell z x.1) (cell z' y.1))
      (M (cell z' y.1) (cell z x.1)) (N (cell z' y.1) (cell z x.1))) :
    Opposed p (slice (liftHalf (Word n) M) z z' x y)
      (slice (liftHalf (Word n) N) z z' x y)
      (slice (liftHalf (Word n) M) z' z y x)
      (slice (liftHalf (Word n) N) z' z y x) := by
  obtain ⟨u,i,o,t,d,f⟩ := c
  exact ⟨u,i,half_slice o d,half_slice t f⟩

def panel (M : Mat (Bool × Row β α n)) (z z' : Bool × β × α) (x y : Tag) : Small n :=
  fun i j => M (z.1,address z.2 x i) (z'.1,address z'.2 y j)

def covers (adj : β → β → Prop) (r : Nat) (f : α → α) (z z' : Bool × β × α) :=
  if z.1 = z'.1 then sameHalf adj z.2 z'.2
  else if z.1 then hits r f z'.2 z.2 else hits r f z.2 z'.2

theorem reversed {A B C D : Small n} (h : Opposed p A B C D) : Opposed p C D A B := by
  obtain ⟨u,i,b,c⟩ := h
  exact ⟨-u,by unfold Sign at *; omega,c,by simpa using b⟩

theorem signs (c : Cube.Data adj S X Y t) (u : Ratios false a) (v : Ratios true b)
    {V : Fin r → A (Bits n)} (q : singleTime r f) (o : ∀ k, Ordered n (V k))
    (w : α → Bool) (z z' : Bool × β × α) (x y : Tag) :
    let M := label false S X Y a f w V
    let N := label true S X Y b f w V
    Opposed (covers adj r f z z') (panel M z z' x y) (panel N z z' x y)
      (panel M z' z y x) (panel N z' z y x) := by
  have scale1 (T : Mat (Row β α n)) : 1 •ₘ T = T := by ext; simp
  have scaleN (T : Mat (Row β α n)) : (-1) •ₘ T = -T := by ext; simp
  have band (i j : β × α) (g h : Tag) :
      let A := crossBand β false f w V
      let B := crossBand β true f w V
      Opposed (hits r f i j) (slice A i j g h) (slice B i j g h)
       (slice Aᵀ j i h g) (slice (-Bᵀ) j i h g) := by
    obtain ⟨d,k,l⟩ := band_signs w q o i j g h
    exact ⟨d,k,l,l.transpose.neg_second⟩
  obtain ⟨i,z⟩ := z
  obtain ⟨j,z'⟩ := z'
  cases i <;> cases j <;>
    simp only [label,join,quad,covers,paritySign,if_true,Bool.false_eq_true,
      Bool.true_eq_false,if_false,scale1,scaleN,Skew.neg_neg]
  · exact both_slices (M:=core S X a) (N:=core S Y b) (z:=z) (z':=z') (x:=x) (y:=y)
      (core_signs c u v z z' x.1 y.1)
  · exact band z z' x y
  · exact reversed (band z' z y x)
  · obtain ⟨d,k,l,g⟩ := both_slices (n:=n) (M:=other S X a) (N:=other S Y b)
      (z:=z) (z':=z') (x:=x) (y:=y) (other_signs c u v z z' x.1 y.1)
    exact ⟨-d,by unfold Sign at *; omega,l.neg_first,g.neg_first⟩

end Skew.Quartic
