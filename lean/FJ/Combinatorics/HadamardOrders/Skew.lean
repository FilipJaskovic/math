import FJ.Combinatorics.HadamardOrders.Construction
namespace Skew

/-- A skew Hadamard matrix H with a symmetric Hadamard matrix D
such that H Dᵀ = D Hᵀ. All products below are ordinary integer dot products. -/
def Amicable (N : Nat) : Prop :=
  ∃ H D : Fin N → Fin N → Int, ∀ i j,
    (H i j = 1 ∨ H i j = -1) ∧
    (D i j = 1 ∨ D i j = -1) ∧
    H i j + H j i = (if i = j then 2 else 0) ∧
    D i j = D j i ∧
    ((List.finRange N).map (fun k => H i k * H j k)).sum = (if i = j then (N:Int) else 0) ∧
    ((List.finRange N).map (fun k => D i k * D j k)).sum = (if i = j then (N:Int) else 0) ∧
    ((List.finRange N).map (fun k => H i k * D j k)).sum =
      ((List.finRange N).map (fun k => D i k * H j k)).sum

open Index
variable {α : Type} [Index α] [DecidableEq α]

def label (i : Fin (size α)) : α := elems.get i

omit [DecidableEq α] in
theorem label_inj (i j : Fin (size α)) : label i = label j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg label⟩
  have d := List.pairwise_iff_getElem.mp (nodup (α:=α))
  have hi : i.val < (elems (α:=α)).length := i.isLt
  have hj : j.val < (elems (α:=α)).length := j.isLt
  have u : ¬i.val < j.val := fun e => d _ _ hi hj e h
  have w : ¬j.val < i.val := fun e => d _ _ hj hi e h.symm
  omega

omit [DecidableEq α] in
theorem dot (X Y : Mat α) (i j : Fin (size α)) :
    ((List.finRange (size α)).map (fun k => X (label i) (label k) * Y (label j) (label k))).sum =
      (X * Yᵀ) (label i) (label j) := by
  have m : (List.finRange (size α)).map (label (α:=α)) = elems := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  let f := fun k => X (label i) k * Y (label j) k
  change ((List.finRange (size α)).map (f ∘ label)).sum = (elems.map f).sum
  rw [← List.map_map,m]

theorem extract (L D : Mat α)
    (sk : Lᵀ = -L) (sy : Dᵀ = D)
    (sq : Square L (1 - (size α:Int))) (dsq : Square D (size α:Int))
    (ad : Anti L D) (sl : ∀ i j, On (i ≠ j) (L i j)) (sd : ∀ i j, Sign (D i j)) :
    Amicable (size α) := by
  let H : Mat α := 1 + L
  have ht : H + Hᵀ = 2 •ₘ 1 := by
    simp only [H,tr_add,tr_one,sk]
    ext; simp only [add_at,neg_at,scale_at]; omega
  have hh : H * Hᵀ = (size α:Int) •ₘ 1 := by
    unfold Square at sq
    simp only [H,tr_add,tr_one,sk,add_mul,mul_add,one_mul,mul_one,mul_neg,sq]
    ext; simp only [add_at,neg_at,scale_at]; grind
  have hd : H * Dᵀ = D * Hᵀ := by
    unfold Anti at ad
    simp only [H,tr_add,tr_one,sk,sy,add_mul,mul_add,one_mul,mul_one,mul_neg,ad]
  have sh (i j : α) : Sign (H i j) := by
    exact ((on_one i j).add (sl i j) (by grind)).1 (by grind)
  refine ⟨fun i j => H (label i) (label j), fun i j => D (label i) (label j), fun i j =>
    ⟨sh _ _,sd _ _,?_,?_,?_,?_,?_⟩⟩
  · change (H + Hᵀ) (label i) (label j) = _
    rw [ht]; simp [label_inj]; split <;> simp
  · exact congrArg (fun X : Mat α => X (label i) (label j)) sy.symm
  · rw [dot,hh]; simp [label_inj]; split <;> simp
  · unfold Square at dsq
    rw [dot,sy,dsq]; simp [label_inj]; split <;> simp
  · rw [dot,dot,hd]

theorem near_all {v n : Nat} (e : v = 2*n+1) (i j : Fin v) : near n i j := by
  unfold near
  by_cases h : i = j
  · have := delta_bounds i j; omega
  · have := delta_flip i j h; omega

theorem finish {v n : Nat} (S : State v n α) (e : v = 2*n+1) : Amicable (16^n*v) := by
  rw [← S.card]
  apply extract (S.k + S.b) S.d
  · rw [tr_add,S.kt,S.bt]; ext; simp; omega
  · exact S.dt
  · apply State.recast (S.kk.add S.bb S.kb)
    rw [S.card,e]; simp; grind
  · apply State.recast S.dd
    rw [S.card,e]; simp; grind
  · exact (S.kd.swap.add S.bd.swap).swap
  · intro i j
    apply On.change ((S.sk i j).add (S.sb i j) (by grind))
    have := near_all e (S.pos i) (S.pos j)
    grind
  · intro i j; exact (S.sd i j).1 ⟨near_all e _ _, trivial⟩

theorem build (v n : Nat) (h : 2*n < v) :
    ∃ (α : Type) (_ : Index α) (_ : DecidableEq α), Nonempty (State v n α) := by
  induction n with
  | zero => exact ⟨Fin v, inferInstance, inferInstance, ⟨base v⟩⟩
  | succ n ih =>
    obtain ⟨β,ix,de,⟨S⟩⟩ := ih (by omega)
    exact ⟨F × β,inferInstance,inferInstance,⟨S.step h⟩⟩

/-- For every odd v, the exponent 4 ((v-1)/2) suffices. -/
theorem all_odd (v : Nat) (hv : v % 2 = 1) : Amicable (2^(4*((v-1)/2))*v) := by
  let n := (v-1)/2
  have e : v = 2*n+1 := by unfold n; omega
  obtain ⟨β,ix,de,⟨S⟩⟩ := build v n (by omega)
  rw [Nat.pow_mul]
  exact finish S e

#print axioms all_odd
end Skew
