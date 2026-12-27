import FJ.Combinatorics.HadamardOrders.Whole

/-! Recover the number of incident placements directly from the
weights. The argument counts the squares of the entries in one row. -/
namespace Skew.Fitting
open Index Poly Band Extension Numbering
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β κ σ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] [Index σ] [DecidableEq σ]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {n b k : Nat} {s : Int} {E : ∀ b, D b → D b → Prop}
  {f : ∀ b, Embedding (D b) σ} {M : ∀ b, Mat (D b × κ)}
  {p : α → β → Bool} {A : β → Mat α}

theorem count_equal (l : List α) (c : Int) :
    sum l (fun _ => c) = c*l.length := by
  induction l with
  | nil => simp [sum]
  | cons i l ih => rw [sum_cons,ih,List.length_cons,Int.natCast_add]; simp [Int.mul_add,Int.add_comm]

theorem get_inject {l : List α} (d : l.Nodup) {i j : Fin l.length} (e : l.get i = l.get j) :
    i = j := by
  have g := List.pairwise_iff_getElem.mp d
  have h : ¬ i.val < j.val := fun r => g _ _ i.isLt j.isLt r e
  have v : ¬ j.val < i.val := fun r => g _ _ j.isLt i.isLt r e.symm
  omega

theorem enumerate (p : β → Bool) (a : (elems.filter p).length = 2^k) :
    ∃ l : Embedding (Bits k) β, ∀ b, p b = true ↔ In l b := by
  let L := elems.filter p
  have d : L.Nodup := List.Pairwise.filter p nodup
  have e : size (Bits k) = size (Fin L.length) := by rw [size_fin,bit_count,← a]
  obtain ⟨g,u⟩ := renumber e
  let l : Embedding (Bits k) β := ⟨fun x => L.get (g x), fun i j h =>
    (u.eq i j).mp (get_inject d h)⟩
  refine ⟨l,fun b => ?_⟩
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.get_of_mem (show b ∈ L from List.mem_filter.mpr ⟨mem b,h⟩)
    obtain ⟨x,v⟩ := u i
    exact ⟨x,congrArg L.get ((v x).mpr rfl)⟩
  · rintro ⟨i,rfl⟩
    exact (List.mem_filter.mp (L.get_mem (g i))).2

theorem row_measure (a : Weighted p A s) (x : α) :
    sum elems (fun y => sum elems (fun i => A i x y * A i x y)) =
    s*((elems.filter (p x)).length:Int) := by
  rw [sum_swap _ _ (fun y i => A i x y * A i x y)]
  simp only [a.rows,if_true]
  have z (l : List β) : sum l (fun i => if p x i then s else 0) =
      s*((l.filter (p x)).length:Int) := by
    induction l with
    | nil => simp [sum]
    | cons i l ih =>
      rw [sum_cons,ih]
      cases h : p x i <;> simp [h,Int.mul_add,Int.add_comm]
  exact z _

theorem by_weight (a : Weighted p A s) (x : α) (u : s ≠ 0)
    (t : sum elems (fun y => sum elems (fun i => A i x y * A i x y)) =
       s*((2^k:Nat):Int)) :
    ∃ l : Embedding (Bits k) β, ∀ b, p x b = true ↔ In l b := by
  rw [row_measure a x] at t
  exact enumerate (p x) (Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left u t))

theorem dense_weight (a : LocalFrames.Cover p p A s) (x : α) :
    sum elems (fun y => sum elems (fun i => A i x y * A i x y)) = (size α:Int) := by
  have z (y : α) : sum elems (fun i => A i x y * A i x y) = 1 := by
    obtain ⟨i,u,v⟩ := a.unique x y
    rw [sum_single elems nodup i (mem i)]
    · rcases u with h|h <;> simp [h]
    · intro j ne; simp [v j ne]
  simp only [z,count_equal,Int.one_mul,size]

theorem dense_incidence (c : size σ = 2^k * n) (n0 : 0 < n) (i : κ)
    (d : partition (fun _ _ => True) f E)
    (a : ∀ i, Pinned (M i) (E i) ((size κ:Int)*n)) : incidence k f := by
  have v := whole_cover d a
  have h := Weighted.mk v.active v.gram
  have u : (size κ:Int)*n ≠ 0 := by
    have q : 0 < size κ := List.length_pos_of_mem (mem i)
    exact Int.mul_ne_zero (by omega) (by omega)
  intro x
  have t := dense_weight v (x,i)
  rw [size_prod,c] at t
  have q : ((2^k*n*size κ:Nat):Int) = (size κ:Int)*n*((2^k:Nat):Int) := by
    simp only [Int.natCast_mul]
    ac_rfl
  obtain ⟨g,w⟩ := by_weight h (x,i) u (t.trans q)
  exact ⟨g,fun j => by simpa only [present,decide_eq_true_eq] using w j⟩

end Skew.Fitting

namespace Skew.Band
open Fitting Extension
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option synthInstance.maxSize 512
variable {β σ : Type} [Index β] [DecidableEq β] [Index σ] [DecidableEq σ]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {n b k : Nat} {E : ∀ b, D b → D b → Prop}
  {f : ∀ b, Embedding (D b) σ}

theorem from_partition (c : size σ = 2^k * n)
    (n0 : 0 < n) (d : partition (fun _ _ => True) f E)
    (a : ∀ i, Ports n b (E i)) :
    SymmetricHadamard (512 * 2^b * (2^k * 2^k) * n) ∧
    Hadamard (512 * 2^b * (2^k * 2^k) * n) := by
  let M := fun i => Classical.choose (a i).exists_label
  have u : size (PanelIndex (Bits b)) = 512 * 2^b := by
    simp only [size_prod,bit_count,size_fin]
    rw [show 512 = 8*8*8 from rfl]; ac_rfl
  have t (i : β) : Pinned (M i) (E i) ((size (PanelIndex (Bits b)):Int)*n) := by
    rw [u,Int.natCast_mul,Int.natCast_pow]
    exact Classical.choose_spec (a i).exists_label
  let i : PanelIndex (Bits b) := (0,0,emptyWord b,0)
  have l := dense_incidence c n0 i d t
  rw [← u]
  exact whole_hadamard c l d t

end Skew.Band
