import FJ.Combinatorics.MaximalDeterminants.Midpoint

/-!
Sums of a specified number of Hadamard matrices. Two signed permutations
transfer a pair of rows, and four implement an arbitrary row of multiples
of four with entries in {0,4,−4}.
-/

namespace FJ.MaxDet

variable {α β γ : Type} [DecidableEq α]

def HSum (I : List α) (J : List β) (W : Matrix α β) (r : Nat) :=
  ∃ L : List (Matrix α β), L.length = r ∧ (∀ H ∈ L, Hadamard I J H) ∧
    ∀ i ∈ I, ∀ j ∈ J, msum L id i j = W i j

variable {I : List α} {J : List β} {A B C : Matrix α β} {r s : Nat}

theorem HSum.zero (I : List α) (J : List β) : HSum I J (fun _ _ => 0) 0 :=
  ⟨[],rfl,by simp,fun _ _ _ _ => rfl⟩

theorem Hadamard.singleton (h : Hadamard I J A) : HSum I J A 1 :=
  ⟨[A],rfl,by simpa using h,fun _ _ _ _ => by simp [msum,Rat.add_zero]⟩

theorem HSum.congr (h : HSum I J A r) (g : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j)
    (l : r = s := by rfl) : HSum I J B s := by
  obtain ⟨L,u,v,z⟩ := h
  exact ⟨L,u.trans l,v,fun i hi j hj => (z i hi j hj).trans (g i hi j hj)⟩

theorem HSum.plus (h : HSum I J A r) (g : HSum I J B s)
    (e : ∀ i ∈ I, ∀ j ∈ J, A i j + B i j = C i j) : HSum I J C (r+s) := by
  obtain ⟨L,t,u,v⟩ := h
  obtain ⟨M,p,q,z⟩ := g
  refine ⟨L++M,by simp [t,p],fun i hi => (List.mem_append.mp hi).elim (u _) (q _),?_⟩
  intro i hi j hj
  rw [msum,total_append]
  change msum L id i j + msum M id i j = _
  rw [v i hi j hj,z i hi j hj,e i hi j hj]

theorem HSum.add (h : HSum I J A r) (g : HSum I J B s) :
    HSum I J (fun i j => A i j+B i j) (r+s) := h.plus g fun _ _ _ _ => rfl

theorem HSum.rows (h : HSum I J A r) {x : α → Rat} (p : ∀ i ∈ I, Sign (x i)) :
    HSum I J (fun i j => x i*A i j) r := by
  obtain ⟨L,t,u,v⟩ := h
  refine ⟨L.map (fun H i j => x i * H i j),by simp [t],?_,?_⟩
  · intro H hH
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hH
    exact (u _ hB).rows p
  intro i hi j hj
  simp only [msum,total_map,id,mul_total]
  exact congrArg (x i * ·) (v i hi j hj)

theorem HSum.pad (h : HSum I J A r) (g : Hadamard I J B) (k : Nat) : HSum I J A (r+2*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show r+2*(k+1) = r+2*k+(1+1) by omega]
    exact ih.plus (g.singleton.add g.neg.singleton) fun _ _ _ _ => by grind

theorem HSum.index {K : List γ} (h : HSum I J A r) (d : K.Nodup) (e : K.length = r) :
    ∃ B : γ → Matrix α β, (∀ k ∈ K, Hadamard I J (B k)) ∧ ∀ i ∈ I, ∀ j ∈ J, msum K B i j = A i j := by
  obtain ⟨L,t,u,v⟩ := h
  obtain ⟨B,b⟩ := assign d (e.trans t.symm) A
  subst L
  refine ⟨B,fun k hk => u _ (List.mem_map.mpr ⟨k,hk,rfl⟩),?_⟩
  intro i hi j hj
  have f := v i hi j hj
  simpa only [msum,total_map,id] using f

def exchange (i k j : α) := if j = i then k else if j = k then i else j

theorem exchange_involutive (i k j : α) : exchange i k (exchange i k j) = j := by
  unfold exchange; grind

theorem Hadamard.exchange_rows (h : Hadamard I J A) {i k : α} (hi : i ∈ I) (hk : k ∈ I) :
    Hadamard I J (fun a b => A (exchange i k a) b) := by
  refine h.reindex (exchange i k) id (fun j hj => by unfold exchange; split <;> grind) ?_ (by simp)
  intro x _ y _ e
  rw [← exchange_involutive i k x,← exchange_involutive i k y,e]

def shuttle (i k : α) (x y : β → Rat) : Matrix α β :=
  fun l j => (δ i l - δ k l) * (x j-y j)

theorem transfer_two (h : Hadamard I J A) (d : J.Nodup)
    {i k : α} (hi : i ∈ I) (hk : k ∈ I) (ne : i ≠ k)
    {x y : β → Rat} (hx : ∀ j ∈ J, Sign (x j)) (hy : ∀ j ∈ J, Sign (y j))
    (p : dot J x y = 0) :
    HSum I J (shuttle i k x y) 2 := by
  obtain ⟨H,t,u,v⟩ := h.extend_pair d hi hk ne hx hy p
  refine t.singleton.plus (t.exchange_rows hi hk).neg.singleton ?_
  intro l _ j hj
  have := u j hj
  have := v j hj
  unfold shuttle exchange δ; grind

theorem transfer_four (h : Hadamard I J A) (d : J.Nodup) (even : J.length%2 = 0)
    {i k : α} (hi : i ∈ I) (hk : k ∈ I) (ne : i ≠ k)
    {x y : β → Rat} (hx : ∀ j ∈ J, Sign (x j)) (hy : ∀ j ∈ J, Sign (y j))
    (p : prod J x = prod J y) :
    HSum I J (shuttle i k x y) 4 := by
  obtain ⟨z,g,q,t⟩ := midpoint d even hx hy p
  exact (transfer_two h d hi hk ne hx g q).plus (transfer_two h d hi hk ne g hy t)
    fun _ _ _ _ => by unfold shuttle; grind

theorem signed_row (h : Hadamard I J A) {i : α} (hi : i ∈ I)
    {x : β → Rat} (p : ∀ j ∈ J, Sign (x j)) :
    HSum I J (fun k j => δ i k * (2*x j)) 2 := by
  let s := fun j => x j * A i j
  have e := h.columns (s := s) (fun j hj => (p j hj).mul (h.1 i hi j hj))
  have g : ∀ k ∈ I, Sign (if i = k then (1 : Rat) else -1) := by
    intro k _; split <;> simp [Sign]
  refine e.singleton.plus (e.rows g).singleton ?_
  intro k _ j hj
  by_cases b : i = k
  · subst k
    have := (h.1 i hi j hj).square
    unfold δ s; grind
  rw [δ_zero b,if_neg b]; grind

theorem unit_row (h : Hadamard I J A) {i : α} (hi : i ∈ I)
    {x : β → Rat} (p : ∀ j ∈ J, x j = 0 ∨ Sign (x j)) :
    HSum I J (fun k j => δ i k * (4*x j)) 4 := by
  let s := fun j => if x j = 0 then (1 : Rat) else x j
  let t := fun j => if x j = 0 then (-1 : Rat) else x j
  have a : ∀ j ∈ J, Sign (s j) := by
    intro j hj; have := p j hj; unfold s; split <;> unfold Sign at * <;> grind
  have b : ∀ j ∈ J, Sign (t j) := by
    intro j hj; have := p j hj; unfold t; split <;> unfold Sign at * <;> grind
  refine (signed_row h hi a).plus (signed_row h hi b) ?_
  intro _ _ _ _
  unfold s t; split <;> grind

end FJ.MaxDet
