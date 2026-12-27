import FJ.Combinatorics.HadamardOrders.Piece

/-! The two diagonal halves have opposite relative signs on reversed
blocks. The ordinary and transposed placements use the same test. -/
namespace Skew.Quartic
open Band Poly Block
set_option linter.unusedSectionVars false

def FourSigns (p : Prop) (a b c d : Int) :=
  ∃ e : Int, Sign e ∧ On p a ∧ On p c ∧ b = e*a ∧ d = (-e)*c

theorem scalar_sign {p : Prop} {x y : Int} (a : On p x) (b : On p y) :
    ∃ e : Int, Sign e ∧ y = e*x := by
  by_cases h : p
  · have u := a.1 h
    have v := b.1 h
    refine ⟨x*y,?_,?_⟩ <;> unfold Sign at * <;> grind
  · exact ⟨1,.inl rfl,by rw [a.2 h,b.2 h,Int.mul_zero]⟩

theorem common_sign {p : Prop} {x y u v : Int} (a : On p x) (b : On p y)
    (h : Sign u) (k : Sign v) :
    FourSigns p (x*u) (x*v) (y*u) (y*(-v)) := by
  refine ⟨u*v,?_,?_,?_,?_,?_⟩
  · unfold Sign at *; grind
  · rw [Int.mul_comm]; exact a.scale h
  · rw [Int.mul_comm]; exact b.scale h
  · unfold Sign at h; grind
  · unfold Sign at h; grind

theorem reverse_sign {p : Prop} {x y u v : Int} (a : On p x) (b : On p y)
    (h : Sign u) (k : Sign v) :
    FourSigns p (x*u) (y*u) (x*v) ((-y)*v) := by
  obtain ⟨e,he,rfl⟩ := scalar_sign a b
  exact ⟨e,he,by rw [Int.mul_comm]; exact a.scale h,
    by rw [Int.mul_comm]; exact a.scale k, by grind, by grind⟩

theorem partner_add_two : ∀ a, eq16 (partnerG (a+2)) (-(partnerG a)) := by decide +kernel

theorem add0 : ∀ a : Phase, a + 0 = a := by decide +kernel

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {a b : α → α → Phase} {adj : β → β → Prop}
  {S X Y : Mat β} {t : Int}

theorem symmetric_edges (c : Cube.Data adj S X Y t) (i j : β) :
    adj i j ↔ adj j i := by
  have a := c.so i j
  have b := c.so j i
  have d : S j i = -S i j := congrArg (fun M : Mat β => M i j) c.st
  unfold On Sign at a b
  grind

theorem with_id (c : Cube.Data adj S X Y t) (i j : β) :
    On (adj i j ∨ i = j) ((1+S) i j) := by
  have h := c.irr i
  exact ((on_one i j).add (c.so i j) (by grind)).change or_comm

def sameHalf (adj : β → β → Prop) (z z' : β × α) :=
  adj z.1 z'.1 ∨ (z.1 = z'.1 ∧ z.2 ≠ z'.2)

def cell (z : β × α) (x : Colour) := (z.1,z.2,x)

theorem core_signs (c : Cube.Data adj S X Y t) (u : Ratios false a) (v : Ratios true b)
    (z z' : β × α) (x y : Colour) :
    let i := cell z x
    let j := cell z' y
    FourSigns (sameHalf adj z z') (core S X a i j) (core S Y b i j)
      (core S X a j i) (core S Y b j i) := by
  obtain ⟨i,k⟩ := z
  obtain ⟨j,l⟩ := z'
  have tx : X j i = X i j := congrArg (fun M : Mat β => M i j) c.xt
  have ty : Y j i = -Y i j := congrArg (fun M : Mat β => M i j) c.yt
  by_cases e : k = l
  · subst l
    simpa [sameHalf,cell,core,half,conference,off,packed,tx,ty] using
      reverse_sign (c.xo i j) (c.yo i j) (signsD x y) (signsD y x)
  · have h := (with_id c j i).change (show adj j i ∨ j = i ↔ adj i j ∨ i = j by
      rw [symmetric_edges c j i,eq_comm (a:=j)])
    have r := common_sign (with_id c i j) h (fullG (a k l) x y) (fullG (b k l) x y)
    have m : G (a l k) y x = G (a k l) x y := by
      simp only [u.skew k l e,Bool.false_eq_true,if_false,add0]; exact symG (a k l) x y
    have n : G (b l k) y x = -G (b k l) x y := by
      rw [v.skew k l e]; exact (add_two (b k l) y x).trans (congrArg Neg.neg (symG (b k l) x y))
    simpa [sameHalf,cell,core,half,conference,off,packed,e,Ne.symm e,m,n] using r

theorem other_signs (c : Cube.Data adj S X Y t) (u : Ratios false a) (v : Ratios true b)
    (z z' : β × α) (x y : Colour) :
    let i := cell z x
    let j := cell z' y
    FourSigns (sameHalf adj z z') (other S X a i j) (other S Y b i j)
      (other S X a j i) (other S Y b j i) := by
  obtain ⟨i,k⟩ := z
  obtain ⟨j,l⟩ := z'
  have tx : X i j = X j i := congrArg (fun M : Mat β => M j i) c.xt
  have ty : Y i j = -Y j i := congrArg (fun M : Mat β => M j i) c.yt
  by_cases e : k = l
  · subst l
    simpa [sameHalf,cell,other,off,packed,tx,ty,← symmetric_edges c i j] using
      reverse_sign (c.xo j i) (c.yo j i) (signsD y x) (signsD x y)
  · have h := (with_id c j i).change (show adj j i ∨ j = i ↔ adj i j ∨ i = j by
      rw [symmetric_edges c j i,eq_comm (a:=j)])
    have r := common_sign h (with_id c i j) (fullPartner (a l k) y x) (fullPartner (b l k) y x)
    have m : partnerG (a k l) x y = partnerG (a l k) y x := by
      simp only [u.skew l k (Ne.symm e),Bool.false_eq_true,if_false,add0]; exact symPartner (a l k) y x
    have n : partnerG (b k l) x y = -partnerG (b l k) y x := by
      rw [v.skew l k (Ne.symm e)]
      exact (partner_add_two (b l k) x y).trans (congrArg Neg.neg (symPartner (b l k) y x))
    simpa [sameHalf,cell,other,off,packed,e,Ne.symm e,m,n,eq_comm (a:=j)] using r

end Skew.Quartic
