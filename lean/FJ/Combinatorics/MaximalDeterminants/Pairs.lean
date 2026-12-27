import FJ.Combinatorics.MaximalDeterminants.Attainment

/-! Product indices and tensor operations, including rectangular factors. -/

namespace FJ.MaxDet

variable {α β γ η : Type}

def pairs (I : List α) (J : List β) := I.flatMap (fun i => J.map (fun j => (i,j)))

@[simp] theorem pairs_nil (J : List β) : pairs ([] : List α) J = [] := rfl
theorem pairs_cons (i : α) (I : List α) (J : List β) :
    pairs (i::I) J = J.map (fun j => (i,j)) ++ pairs I J := rfl

@[simp] theorem mem_pairs {I : List α} {J : List β} {x : α × β} :
    x ∈ pairs I J ↔ x.1 ∈ I ∧ x.2 ∈ J := by
  obtain ⟨i,j⟩ := x
  simp [pairs]

@[simp] theorem length_pairs (I : List α) (J : List β) :
    (pairs I J).length = I.length * J.length := by
  induction I <;> simp [pairs_cons, *,Nat.succ_mul,Nat.add_comm]

theorem pairs_nodup {I : List α} {J : List β} (d : I.Nodup) (e : J.Nodup) :
    (pairs I J).Nodup := by
  induction I with
  | nil => simp
  | cons i I ih =>
    obtain ⟨h,t⟩ := List.nodup_cons.mp d
    rw [pairs_cons,List.nodup_append]
    refine ⟨nodup_map (by simp) e,ih t,?_⟩
    simp; grind

theorem total_pairs (I : List α) (J : List β) (f : α × β → Rat) :
    total (pairs I J) f = total I (fun i => total J (fun j => f (i,j))) := by
  induction I <;> simp [pairs_cons,total_append, *]

theorem total_product (I : List α) (J : List β) (f : α → Rat) (g : β → Rat) :
    total (pairs I J) (fun u => f u.1 * g u.2) = total I f * total J g := by
  rw [total_pairs]
  simp only [mul_total,total_mul]

theorem prod_append (I J : List α) (f : α → Rat) :
    prod (I ++ J) f = prod I f * prod J f := by
  induction I <;> simp [*,Rat.mul_assoc]

theorem prod_pairs (I : List α) (J : List β) (f : α × β → Rat) :
    prod (pairs I J) f = prod I (fun i => prod J (fun j => f (i,j))) := by
  induction I <;> simp [pairs_cons,prod_append, *]

def tensor (A : Matrix α γ) (B : Matrix β η) : Matrix (α × β) (γ × η) :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem tensor_gram (A : Matrix α γ) (B : Matrix β η) (I : List γ) (J : List η) :
    gram (pairs I J) (tensor A B) = tensor (gram I A) (gram J B) := by
  funext i j
  unfold gram mm tensor transpose
  rw [← total_product]
  apply total_congr
  intro k _; grind

theorem transpose_tensor (A : Matrix α γ) (B : Matrix β η) :
    transpose (tensor A B) = tensor (transpose A) (transpose B) := rfl

theorem tensor_signs {I : List α} {J : List β} {K : List γ} {L : List η}
    {A : Matrix α γ} {B : Matrix β η} (h : Signs A I K) (g : Signs B J L) :
    Signs (tensor A B) (pairs I J) (pairs K L) := by
  intro x hx y hy
  obtain ⟨a,b⟩ := mem_pairs.mp hx
  obtain ⟨c,d⟩ := mem_pairs.mp hy
  exact (h _ a _ c).mul (g _ b _ d)

def tagged (I : List α) (J : List β) : List (α ⊕ β) := I.map .inl ++ J.map .inr
@[simp] theorem length_tagged (I : List α) (J : List β) :
    (tagged I J).length = I.length + J.length := by simp [tagged]
@[simp] theorem mem_left {I : List α} {J : List β} {i : α} :
    Sum.inl i ∈ tagged I J ↔ i ∈ I := by simp [tagged]
@[simp] theorem mem_right {I : List α} {J : List β} {j : β} :
    Sum.inr j ∈ tagged I J ↔ j ∈ J := by simp [tagged]

theorem tagged_nodup {I : List α} {J : List β} (d : I.Nodup) (e : J.Nodup) :
    (tagged I J).Nodup := by
  exact List.nodup_append.mpr ⟨nodup_map (by simp) d,nodup_map (by simp) e,by simp⟩

theorem total_tagged (I : List α) (J : List β) (f : α ⊕ β → Rat) :
    total (tagged I J) f = total I (fun i => f (.inl i)) + total J (fun j => f (.inr j)) := by
  simp [tagged,total_append]

def join (A : Matrix α γ) (B : Matrix α η) (C : Matrix β γ) (D : Matrix β η) :
    Matrix (α ⊕ β) (γ ⊕ η)
  | .inl i,.inl j => A i j
  | .inl i,.inr j => B i j
  | .inr i,.inl j => C i j
  | .inr i,.inr j => D i j

theorem δ_pair [DecidableEq α] [DecidableEq β] (i j : α × β) :
    δ i j = δ i.1 j.1 * δ i.2 j.2 := by
  obtain ⟨a,b⟩ := i; obtain ⟨c,d⟩ := j
  simp [δ]; split <;> split <;> simp_all <;> grind

theorem total_preimage [DecidableEq α] {I : List α} (d : I.Nodup)
    (J : List β) {i : α} (hi : i ∈ I) (x : Rat) :
    spread (pairs I J) (fun _ => x) Prod.fst i = J.length * x := by
  unfold spread
  rw [total_pairs]
  simp only [total_const]
  rw [mul_total, total_δ d hi (fun _ => x)]

theorem count_preimage [DecidableEq α] {I : List α} (d : I.Nodup)
    (J : List β) {i : α} (hi : i ∈ I) :
    (pairs I J).countP (fun p => decide (p.1 = i)) = J.length := by
  have t := total_preimage d J hi 1
  rw [spread_const,Rat.mul_one,Rat.mul_one] at t
  exact Rat.natCast_inj.mp t

theorem pairs_image {I : List α} {J : List β} (h : 0 < J.length) :
    ∀ b, b ∈ I ↔ b ∈ (pairs I J).map Prod.fst := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil J (by intro e; simp [e] at h)
  intro b
  exact ⟨fun hb => List.mem_map.mpr ⟨(b,j),mem_pairs.mpr ⟨hb,hj⟩,rfl⟩,
    fun hb => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      exact (mem_pairs.mp hx).1⟩

/-- This gives actual maximizing matrices whenever the selected block count divides v. -/
theorem ehlich_witness {n m : Nat} (p : 0 < n) (size : 4*n+3 = classes n*m) :
    let I := List.finRange (classes n)
    let T := pairs I (List.finRange m)
    let G := fun i j : Fin (classes n) × Fin m => base n * δ i j + kernel Prod.fst i j
    T.length = 4*n+3 ∧ PD G T ∧ det G T = base n ^ T.length * level (ratio n 3) (classes n) := by
  intro I T G
  have hm : 0 < m := by
    by_cases e : m = 0
    · simp [e] at size
    omega
  have di := List.nodup_finRange (classes n)
  have dj := List.nodup_finRange m
  have ht : T.length = 4*n+3 := by simp [T,I,size]
  refine ⟨ht,equal_attains p (pairs_nodup di dj) ht Prod.fst I di
    (pairs_image (by simpa using hm)) (by simp [I]) ?_⟩
  intro b hb
  rw [count_preimage di _ hb,length_pairs,Nat.mul_comm]

end FJ.MaxDet
