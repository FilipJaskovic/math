import FJ.Combinatorics.HadamardOrders.Widen

/-! Block Grams and the two Walsh expansions at the cyclic evaluation. -/
namespace Skew.Sym
open Index Poly
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {n q : Int}

abbrev Grid (α : Type) := Bool → Bool → Mat α

def block (V : Mat (Bool × α)) (i j : Bool) : Mat α :=
  ⟨fun x y => V (i,x) (j,y)⟩

def row (V : Grid α) (i k : Bool) :=
  V i false * (V k false)ᵀ + V i true * (V k true)ᵀ

def col (V : Grid α) (j l : Bool) :=
  (V false j)ᵀ * V false l + (V true j)ᵀ * V true l

structure Balanced (V : Grid α) (n : Int) : Prop where
  rows : ∀ i j, row V i j = if i = j then n •ₘ (1 : Mat α) else 0
  cols : ∀ i j, col V i j = if i = j then n •ₘ (1 : Mat α) else 0

theorem block_rows {V : Mat (Bool × α)} (H : V * Vᵀ = n •ₘ 1) (i k : Bool) :
    row (block V) i k = if i = k then n •ₘ (1 : Mat α) else 0 := by
  ext x y
  have a := congrArg (fun T : Mat (Bool × α) => T (i,x) (k,y)) H
  change sum (pairs [false,true] elems)
    (fun z => V (i,x) z * V (k,y) z) = (n •ₘ 1 : Mat (Bool × α)) (i,x) (k,y) at a
  rw [sum_pairs,sum_cons,sum_cons] at a
  simp only [row,block,add_at,mul_at,tr_at]
  simp only [sum,List.map_nil,List.sum_nil,Int.add_zero] at a
  change sum elems (fun z => V (i,x) (false,z) * V (k,y) (false,z)) +
      sum elems (fun z => V (i,x) (true,z) * V (k,y) (true,z)) = _
  refine Eq.trans a ?_
  split <;> simp [*]

theorem balanced {V : Mat (Bool × α)} (H : V * Vᵀ = n •ₘ 1) : Balanced (block V) n := by
  refine ⟨block_rows H, fun i j => ?_⟩
  have e := flip_gram H
  have f : Vᵀ * Vᵀᵀ = n •ₘ 1 := by rw [tr_tr,e]
  exact block_rows f i j

def after (V : Grid α) (S : Mat α) : Grid α := fun i j => V i j * S
def before (V : Grid α) (S : Mat α) : Grid α := fun i j => S * V i j

theorem sandwich {S : Mat α} (g : S * S = q •ₘ 1) (A B : Mat α) :
    (A * S) * (S * B) = q •ₘ (A * B) := by
  rw [← assoc,assoc A,g,mul_scale,mul_one,scale_mul]

theorem inner {S : Mat α} (g : S * S = q •ₘ 1)
    {A B C D : Mat α} {p : Prop} [Decidable p]
    (e : A * B + C * D = if p then n •ₘ 1 else 0) :
    A * S * (S * B) + C * S * (S * D) =
      if p then (q*n) •ₘ (1 : Mat α) else 0 := by
  rw [sandwich g,sandwich g]
  have z (L M : Mat α) : q •ₘ L + q •ₘ M = q •ₘ (L+M) := by ext; simp [Int.mul_add]
  rw [z,e]
  split <;> ext <;> simp [Int.mul_assoc]

theorem outer {S : Mat α} (g : S * S = q •ₘ 1)
    {A B C D : Mat α} {p : Prop} [Decidable p]
    (e : A * B + C * D = if p then n •ₘ 1 else 0) :
    S * A * (B * S) + S * C * (D * S) =
      if p then (q*n) •ₘ (1 : Mat α) else 0 := by
  rw [assoc S A,assoc S C,← mul_add,← assoc A,← assoc C,← add_mul,e]
  split
  · rw [scale_mul,one_mul,mul_scale,g,scale_twice,Int.mul_comm n]
  · simp

theorem Balanced.expand {V : Grid α} (H : Balanced V n)
    {S : Mat α} (ht : Sᵀ = S) (hs : S * S = q •ₘ 1) :
    Balanced (after V S) (q*n) ∧ Balanced (before V S) (q*n) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i j
    simp only [row,after,tr_mul,ht]
    exact inner hs (H.rows i j)
  · intro i j
    simp only [col,after,tr_mul,ht]
    exact outer hs (H.cols i j)
  · intro i j
    simp only [row,before,tr_mul,ht]
    exact outer hs (H.rows i j)
  · intro i j
    simp only [col,before,tr_mul,ht]
    exact inner hs (H.cols i j)

theorem switch (V : Grid α) {S : Mat α} (g : S * S = q •ₘ 1) (i j : Bool) :
    S * after V S i j = before V S i j * S ∧
    S * before V S i j = after V S i j * S := by
  simp only [after,before,assoc]
  rw [← assoc S S,g,scale_mul,mul_scale,one_mul,mul_one]
  exact ⟨True.intro,rfl⟩

open scoped Classical
private local instance (b : Nat) : Index (Bits b) := bitsIndex b

theorem walsh_exists (b : Nat) :
    ∃ T : Mat (Bits b), Tᵀ = T ∧ T * T = (2^b : Int) •ₘ 1 ∧ ∀ x y, Sign (T x y) := by
  induction b with
  | zero =>
    refine ⟨1,tr_one,?_,?_⟩
    · ext; simp
    · intro x y
      have e : x = y := by cases x; cases y; rfl
      simp [Sign,e]
  | succ b ih =>
    obtain ⟨T,ht,hg,hs⟩ := ih
    have wt : hadᵀ = had := by apply Mat.ext; decide +kernel
    have wg : had * had = 2 •ₘ 1 := by apply Mat.ext; decide +kernel
    refine ⟨had ⊗ T,?_,?_,fun x y => sign_mul (w_sign x.1 y.1) (hs x.2 y.2)⟩
    · exact Eq.trans (tr_tensor had T) (by rw [wt,ht])
    · have a : (had ⊗ T) * (had ⊗ T) = (2^(b+1):Int) •ₘ (1 : Mat (Bool × Bits b)) := by
        rw [tensor_mul,wg,hg,scales,Int.pow_succ,Int.mul_comm 2]
      refine Eq.trans a ?_
      ext u v
      change ((2^(b+1):Int) * (if u = v then (1:Int) else 0)) = _
      change _ = (2^(b+1):Int) * (@ite Int (u = v)
        (Classical.propDecidable _) 1 0)
      congr 2

variable {b h v : Nat}

def evalV (P : Packet b h) (e : h+1 ≤ v) : Mat (Bool × Bits b × Fin v) :=
  ⟨fun (i,x,r) (j,y,s) => P.eval e (i,x) (j,y) r s⟩

theorem eval_gram (P : Packet b h) (e : h+1 ≤ v) :
    evalV P e * (evalV P e)ᵀ = (2*(h:Int)) •ₘ 1 := by
  have g := flatten_rows (P.rows_eval e)
  ext ⟨i,x,r⟩ ⟨j,y,s⟩
  have t := congrArg (fun M : Mat (Bits (b+1) × Fin v) => M ((i,x),r) ((j,y),s)) g
  simp only [mul_at,tr_at,evalV,flatten,scale_at,one_at] at t ⊢
  change sum (pairs elems (pairs elems elems)) _ = _
  simp only [sum_pairs]
  change sum (pairs (pairs [false,true] (elems (α:=Bits b))) elems)
      (fun z : (Bool × Bits b) × Fin v =>
        P.eval e (i,x) z.1 r z.2 * P.eval e (j,y) z.1 s z.2) = _ at t
  rw [sum_pairs] at t
  rw [sum_pairs] at t
  refine Eq.trans t ?_
  have d : (((i,x) : Bits (b+1)),r) = ((j,y),s) ↔ (i,x,r) = (j,y,s) := by
    change ((i,x),r) = ((j,y),s) ↔ _
    simp [and_assoc]
  split <;> split <;> grind


/-- Multiplication by a sign matrix on one colour fills exactly
the positive shifts. The other multiplication uses the row condition. -/
theorem filled (P : Packet b h) (H : P.Full) (e : h+1 ≤ v)
    (T : Mat (Bits b)) (sg : ∀ i j, Sign (T i j))
    (i j : Bool) (x y : Bits b) (r s : Fin v) :
    let V := block (evalV P e)
    let S := T ⊗ (1 : Mat (Fin v))
    On (1 ≤ delta r s ∧ delta r s < h+1) (after V S i j (x,r) (y,s)) ∧
    On (1 ≤ delta r s ∧ delta r s < h+1) (before V S i j (x,r) (y,s)) := by
  let V := block (evalV P e)
  let S := T ⊗ (1 : Mat (Fin v))
  have a : after V S i j (x,r) (y,s) =
      sum elems (fun z => cyclic e (P.V (j,z) (i,x)) r s * T z y) := by
    change sum (pairs elems elems)
      (fun z => cyclic e (P.V (j,z.1) (i,x)) r z.2 *
          (T z.1 y * (1 : Mat (Fin v)) z.2 s)) = _
    rw [sum_pairs]
    apply congrArg (sum _)
    funext z
    rw [sum_single elems nodup s (mem s)]
    · simp
    · intro t ne; simp [ne]
  have c : before V S i j (x,r) (y,s) =
      sum elems (fun z => T x z * cyclic e (P.V (j,y) (i,z)) r s) := by
    change sum (pairs elems elems)
      (fun z => T x z.1 * (1 : Mat (Fin v)) r z.2 *
          cyclic e (P.V (j,y) (i,z.1)) z.2 s) = _
    rw [sum_pairs]
    apply congrArg (sum _)
    funext z
    rw [sum_single elems nodup r (mem r)]
    · simp
    · intro t ne; simp [Ne.symm ne]
  dsimp only
  rw [a,c]
  by_cases d : 1 ≤ delta r s ∧ delta r s < h+1
  · let t : Fin h := ⟨delta r s - 1,by omega⟩
    have dt : delta r s = t.val+1 := by dsimp [t]; omega
    obtain ⟨u,hu⟩ := P.column (i,x) j t
    obtain ⟨z,hz⟩ := H (j,y) i t
    simp only [cyclic_in e _ r s t dt]
    rw [sum_single elems nodup u (mem u),sum_single elems nodup z (mem z)
      (fun l => T x l * P.V (j,y) (i,l) t)]
    · exact ⟨⟨fun _ => sign_mul ((hu u).1 rfl) (sg _ _), by grind⟩,
        ⟨fun _ => sign_mul (sg _ _) ((hz z).1 rfl), by grind⟩⟩
    · intro l ne; rw [(hz l).2 ne,Int.mul_zero]
    · intro l ne; rw [(hu l).2 ne,Int.zero_mul]
  · simp only [cyclic_out e _ r s d,Int.mul_zero,Int.zero_mul]
    have z := sum_vanish (elems (α:=Bits b)) (fun _ => 0) (fun _ => rfl)
    simp [z,On,d]

end Skew.Sym
