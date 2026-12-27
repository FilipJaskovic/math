import FJ.Combinatorics.HadamardOrders.Matching

/-! Restore the pairing after the doubling and recover the original packet type. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {h b : Nat} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def change (f : β → α) (M : Mat α) : Mat β := ⟨fun i j => M (f i) (f j)⟩

theorem Normal.change {F : Fin h → Mat α} {n : Int} (H : Normal F n)
    (f : β → α) (e : ∀ y, ∃ x, ∀ t, f t = y ↔ t = x) :
    Normal (fun i => Poly.change f (F i)) n := by
  intro φ
  ext i j
  rw [cross_at]
  have z := congrArg (fun U : Mat α => U (f i) (f j)) (H φ)
  rw [cross_at] at z
  let g (t : α) := correlation (fun s => F s t (f i)) (fun s => F s t (f j)) φ
  have t := congrArg (fun U : Mat Bool => U false false) (total_reindex f e
    (fun t => ⟨fun _ _ => g t⟩))
  change sum elems (fun x => g (f x)) = sum elems g at t
  change sum elems (fun x => g (f x)) = _
  rw [t]
  have eq : f i = f j ↔ i = j := by
    obtain ⟨x,hx⟩ := e (f j)
    rw [hx,← (hx j).mp rfl]
  simpa only [g,scale_at,one_at,eq] using z

/-- Within a fixed new colour, changing p also changes the old colour. -/
def old : Coord (Bool × α) → Bool × Coord α
  | (c,p,t,x) => (t,c ^^ p,p,x)

theorem old_unique (y : Bool × Coord α) : ∃ x, ∀ t, old t = y ↔ t = x := by
  rcases y with ⟨t,c,p,x⟩
  refine ⟨(c ^^ p,p,t,x),fun ⟨d,q,r,y⟩ => ?_⟩
  cases p <;> cases q <;> cases c <;> cases d <;> simp [old] <;> grind

theorem matching_away {M N : Coeff α} (P : Panel M) (Q : Panel N) :
    Matching (change old (quad M 0 0 N)) := by
  intro c d x
  rcases x with ⟨t,x⟩
  cases t
  · obtain ⟨y,a,h⟩ := P x
    refine ⟨(false,y),a, fun p q ⟨r,z⟩ => ?_⟩
    cases r
    · simpa only [change,old,quad,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,true_and] using h (c ^^ p) (d ^^ q) p q z
    · simp [change,old,quad,On]
  · obtain ⟨y,a,h⟩ := Q x
    refine ⟨(true,y),a, fun p q ⟨r,z⟩ => ?_⟩
    cases r
    · simp [change,old,quad,On]
    · simpa only [change,old,quad,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq,true_and] using h (c ^^ p) (d ^^ q) p q z

theorem matching_middle :
    Matching (change old (quad 0 (flipBit (α:=α)) flipBit 0)) := by
  intro c d x
  rcases x with ⟨t,x⟩
  refine ⟨(!t,x),c ^^ d, fun p q ⟨r,z⟩ => ?_⟩
  have e : (c ^^ p) = (d ^^ q) ↔ q = (p ^^ (c ^^ d)) := by
    cases c <;> cases d <;> cases p <;> cases q <;> decide
  cases t <;> cases r <;> simp [change,old,quad,On,flip_entry,e] <;>
    split <;> have := w_sign p q <;> grind

def Regular (F : Fin h → Coeff α) : Prop :=
  Normal F (2*h) ∧ ∀ i, Matching (F i) ∧ Matching (F i)ᵀ

theorem Regular.step {F : Fin h → Coeff α} (P : Regular F) :
    ∃ G : Fin (4*h+1) → Coeff (Bool × α), Regular G := by
  obtain ⟨A,S⟩ := exists_spread F
  let D := fun i => twisted (A (turn i))ᵀ
  let G := fun i => change old (border flipBit A D i)
  have corners : Corner flipBit A D := by
    refine ⟨flip_tr,flip_sq,fun i => ?_⟩
    simp only [D,turn_turn]
    rcases place_cover i with rfl|⟨u,v,k,rfl⟩
    · simp [S.1,twisted_zero,scale_zero]; ext;simp
    · rw [S.2]; exact (layer_pattern_tr _ (P.2 k).2 u v).twist.1
  refine ⟨G,?_,?_⟩
  · have H := (corners.border_normal (S.normal P.1)).change old old_unique
    rw [show 4*(2*(h:Int))+2 = 2*((4*h+1:Nat):Int) by omega] at H
    exact H
  intro i
  have tr (M : Mat (Bool × Coord α)) : (change old M)ᵀ = change old Mᵀ := rfl
  rcases place_cover i with rfl|⟨u,v,k,rfl⟩
  · simp only [G,border,central,D,turn_mid,S.1,tr_zero,twisted_zero,if_true,
      tr,quad_tr,flip_tr]
    exact ⟨matching_middle,matching_middle⟩
  · have p : Panel (D (place u v k)) ∧ Panel (D (place u v k))ᵀ := by
      rcases place_cover (turn (place u v k)) with bad|⟨r,s,j,hj⟩
      · have a := congrArg turn bad
        rw [turn_turn,turn_mid] at a
        exact (place_ne u v k a).elim
      · simp only [D,hj,S.2,twist_tr,tr_tr]
        exact ⟨(layer_pattern_tr _ (P.2 j).2 _ _).twist.2,
          (layer_pattern _ (P.2 j).1 _ _).twist.2⟩
    simp only [G,border,central,if_neg (place_ne u v k),S.2,tr,quad_tr,tr_zero]
    exact ⟨matching_away (layer_pattern _ (P.2 k).1 _ _).panel p.1,
      matching_away (layer_pattern_tr _ (P.2 k).2 _ _).panel p.2⟩

end Skew.Poly

namespace Skew
open Poly Index
open scoped Classical
variable {b h : Nat}
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

/-- b unlabelled bits in addition to the colour and the paired bit. -/
def Packet.coeff (P : Packet (b+1) h) (i : Fin h) : Coeff (Bits b) :=
  ⟨fun x y => P.V x y i⟩

def Packet.Paired (P : Packet (b+1) h) : Prop :=
  ∀ i, Matching (P.coeff i) ∧ Matching (P.coeff i)ᵀ

theorem Packet.Paired.regular {P : Packet (b+1) h} (H : P.Paired) :
    Regular P.coeff := by
  refine ⟨?_,H⟩
  intro φ
  ext i j
  rw [cross_at]
  change sum elems (fun x : Bits (b+2) => correlation (P.V x i) (P.V x j) φ) = _
  rw [bit_sum,scale_at,one_at]
  have z := P.gram i j φ
  rw [Int.mul_comm (2 * _ * _),ite_mul]
  refine Eq.trans z ?_
  congr 1 <;> apply Subsingleton.elim

theorem packet_of_regular {F : Fin h → Coeff (Bits b)} (H : Regular F) :
    ∃ P : Packet (b+1) h, P.Paired ∧ P.coeff = F := by
  let V := fun x y i => F i x y
  have column (j : Coord (Bits b)) (c : Bool) (i : Fin h) :
      ∃ t : Bits (b+1), ∀ u : Bits (b+1), On (u = t) (V (c,u) j i) := by
    rcases j with ⟨d,p,x⟩
    obtain ⟨y,a,o⟩ := (H.2 i).2 d c x
    refine ⟨(p ^^ a,y),fun ⟨q,z⟩ => ?_⟩
    exact (o p q z).change (iff_of_eq (Prod.mk.injEq q z (p ^^ a) y)).symm
  have gram (i j : Coord (Bits b)) (φ : Int → Int) :
      isum (b+2) (fun u => correlation (V u i) (V u j) φ) =
      if i = j then 2*(h:Int)*φ 0 else 0 := by
    have e := congrArg (fun U : Coeff (Bits b) => U i j) (H.1 φ)
    rw [cross_at,scale_at,one_at] at e
    rw [← bit_sum]
    change sum elems (fun u : Coord (Bits b) => correlation (fun t => F t u i)
      (fun t => F t u j) φ) = _
    rw [e,Int.mul_comm (2 * _ * _),ite_mul]
  refine ⟨⟨V,column,?_⟩,H.2,rfl⟩
  intro i j φ
  refine Eq.trans (gram i j φ) ?_
  congr 1 <;> apply Subsingleton.elim

private theorem regular_dec {α : Type} [Index α] {d e : DecidableEq α}
    {F : Fin h → Coeff α} :
    @Regular α h _ d F → @Regular α h _ e F := by
  rw [Subsingleton.elim d e]; exact id

/-- Lemma 2.2, the step that preserves the pairing at log-width b+3. -/
theorem paired_step (P : Packet (b+1) h) (H : P.Paired) :
    ∃ Q : Packet (b+2) (4*h+1), Q.Paired := by
  obtain ⟨F,hF⟩ := H.regular.step
  obtain ⟨Q,hQ,_⟩ := packet_of_regular (b:=b+1) (F:=F) (regular_dec hF)
  exact ⟨Q,hQ⟩

#print axioms paired_step
end Skew
