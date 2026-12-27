import FJ.Combinatorics.MaximalDeterminants.Maximizers
import FJ.Combinatorics.MaximalDeterminants.Blocks

/-!
The Ehlich inequality for all weighted kernels of diagonal three having
off-diagonal entries either −1 or of absolute value at least three. In the
congruence class −1 modulo four the extremizers have a canonical partition.
-/

namespace FJ.MaxDet

variable {α β : Type}

theorem distinct_image [DecidableEq β] (l : List β) :
    ∃ t : List β, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨t,d,p⟩ := ih
    by_cases h : i ∈ t
    · exact ⟨t,d,fun x => by rw [List.mem_cons,← p]; grind⟩
    exact ⟨i::t,List.nodup_cons.mpr ⟨h,d⟩,fun x => by simp [p]⟩

def spread [DecidableEq β] (I : List α) (w : α → Rat) (c : α → β) (b : β) :=
  total I (fun i => δ b (c i) * w i)

theorem spread_sum [DecidableEq β] {I : List α} {J : List β} (d : J.Nodup)
    (w : α → Rat) {c : α → β} (h : ∀ i ∈ I, c i ∈ J) :
    total J (spread I w c) = total I w := by
  unfold spread
  rw [total_comm J I (fun b i => δ b (c i) * w i)]
  apply total_congr
  intro i hi
  rw [total_congr (g := fun b => δ (c i) b * w i) (fun b _ => by rw [δ_symm b])]
  exact total_δ d (h i hi) (fun _ => w i)

theorem spread_pos [DecidableEq β] {I : List α} {w : α → Rat} {c : α → β}
    (p : ∀ i ∈ I, 0 < w i) {b : β} (h : b ∈ I.map c) : 0 < spread I w c b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hn : ∀ j ∈ I, 0 ≤ δ (c i) (c j) * w j := by
    intro j hj
    by_cases e : c i = c j
    · rw [e,δ_self,Rat.one_mul]; exact Rat.le_of_lt (p j hj)
    rw [δ_zero e,Rat.zero_mul]; exact Rat.le_refl
  have a := term_le_total hn hi
  rw [δ_self,Rat.one_mul] at a
  have := p i hi
  unfold spread; grind

theorem spread_const [DecidableEq β] (I : List α) (c : α → β) (b : β) (r : Rat) :
    spread I (fun _ => r) c b = (I.countP (fun i => decide (c i = b)) : Rat) * r := by
  induction I with
  | nil => simp [spread]
  | cons i I ih =>
    simp only [spread,total_cons,List.countP_cons,decide_eq_true_eq,Rat.natCast_add] at ih ⊢
    by_cases e : c i = b
    · simp [e,ih]; grind
    · simp [e,δ_zero (Ne.symm e),ih,Rat.zero_add,Rat.add_zero]

def kernel [DecidableEq β] (c : α → β) : Matrix α α := fun i j => 4*δ (c i) (c j) - 1

variable [DecidableEq α] {I : List α} {w : α → Rat} {C : Matrix α α}

theorem kernel_score (d : I.Nodup) (p : ∀ i ∈ I, 0 < w i) :
    weighted w (kernel id) I = score (I.map w) := by
  rw [weighted_eq p]
  have e : (fun i j => δ i j + w i * kernel id i j) =
      fun i j => diag (fun k => factor (w k)) i j + w i * (-1) := by
    funext i j
    unfold diag factor kernel
    simp only [id]; grind
  rw [e,det_diagonal_update d (fun k => factor (w k)) w (fun _ => -1)
    (fun i hi => Rat.ne_of_gt (factor_pos (p i hi)))]
  simp only [score,prod_map,total_map,part,total_mul]; grind

theorem compressed_score [DecidableEq β] (d : I.Nodup) (p : ∀ i ∈ I, 0 < w i)
    {c : α → β} {J : List β} (dj : J.Nodup) (cj : ∀ b, b ∈ J ↔ b ∈ I.map c)
    (h : ∀ i ∈ I, ∀ j ∈ I, C i j = kernel c i j) :
    weighted w C I = score (J.map (spread I w c)) := by
  let A : Matrix α β := fun i b => w i * (4 * δ (c i) b - 1)
  let B : Matrix β α := fun b i => δ b (c i)
  have f : ∀ i ∈ I, ∀ j ∈ I, mm J A B i j = w i * C i j := by
    intro i hi j hj
    have hc := (cj _).mpr (List.mem_map_of_mem hj)
    rw [h i hi j hj]
    unfold mm B
    rw [total_congr (g := fun b => δ (c j) b * A i b) (fun b _ => by rw [δ_symm b,Rat.mul_comm])]
    exact total_δ dj hc (A i)
  have g : ∀ b a, mm I B A b a = spread I w c b * kernel id b a := by
    intro b a
    unfold mm A B spread kernel
    rw [← total_mul]
    apply total_congr
    intro i _
    by_cases e : b = c i
    · rw [e,δ_self]; simp [id]
    rw [δ_zero e]; simp
  rw [weighted_eq p,← kernel_score dj (fun b hb => spread_pos p ((cj b).mp hb)),
    weighted_eq (fun b hb => spread_pos p ((cj b).mp hb))]
  refine Eq.trans ?_ ((sylvester d dj A B).trans ?_)
  · exact minor_congr fun i hi j hj => by rw [f i hi j hj]
  · exact minor_congr fun i _ j _ => by rw [g]

def Three (C : Matrix α α) (I : List α) :=
  (∀ i ∈ I, C i i = 3) ∧ (∀ i ∈ I, ∀ j ∈ I, i ≠ j → C i j = -1 ∨ Large C 3 i j)

omit [DecidableEq α] in
theorem Three.subset {J : List α} (d : Three C I) (sub : J ⊆ I) : Three C J :=
  ⟨fun i hi => d.1 i (sub hi),fun i hi j hj => d.2 i (sub hi) j (sub hj)⟩

theorem three_bound {s B : Rat} (hs : 1 ≤ s) (env : Envelope s B) (sym : Symmetric C)
    (h : Valid w C I) (d : Three C I) (m : total I w ≤ s) : weighted w C I ≤ B := by
  obtain ⟨J,z,sub,v,r,t,g⟩ := reduce_support sym h d.1
  have dj := d.subset sub
  have e : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → C i j = -1 := fun i hi j hj ne =>
    (dj.2 i hi j hj ne).resolve_right (r i hi j hj ne)
  rw [reduced_score v dj.1 e] at g
  apply Rat.le_trans g
  apply score_bound hs env
  · intro x hx; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact v.positive i hi
  · simpa only [mass,total_map,id] using Rat.le_trans t m

def label (C : Matrix α α) (I : List α) (i : α) := I.map (fun k => C k i)

theorem three_structure {s B : Rat} (hs : 1 ≤ s) (env : Envelope s B) (sym : Symmetric C)
    (h : Valid w C I) (d : Three C I) (exc : ∀ i ∈ I, ∀ j ∈ I, C i j ≠ -3)
    (m : total I w ≤ s) (g : weighted w C I = B) :
    ∀ i ∈ I, ∀ j ∈ I, C i j = kernel (label C I) i j := by
  intro i hi j hj
  unfold kernel
  by_cases e : label C I i = label C I j
  · have a := List.map_eq_map_iff.mp e i hi
    rw [e,δ_self,← a,d.1 i hi]; grind
  rw [δ_zero e]
  have ne : i ≠ j := by grind
  rcases d.2 i hi j hj ne with t|bad
  · grind
  obtain ⟨J,z,sub,_,v,t,l,tie⟩ := compress_pair sym h hi hj ne (d.1 i hi) (d.1 j hj) bad
  have b := three_bound hs env sym v (d.subset sub) (Rat.le_trans t m)
  obtain ⟨r,q,f,u⟩ := tie (by grind)
  have ar : r = 1 ∨ r = -1 := by
    have a : (r-1)*(r+1) = 0 := by grind
    have := Rat.mul_eq_zero.mp a; grind
  have hr : r = 1 := by have := exc i hi j hj; grind
  exact False.elim (e (List.map_eq_map_iff.mpr fun k hk => by rw [u k hk,hr,Rat.one_mul]))

theorem three_eq {s : Rat} {k : Nat} (hs : 1 ≤ s) (peak : StrictEnvelope s k)
    (sym : Symmetric C) (h : Valid w C I) (d : Three C I)
    (exc : ∀ i ∈ I, ∀ j ∈ I, C i j ≠ -3) (m : total I w ≤ s)
    (g : weighted w C I = level s k) :
    ∃ J : List (List Rat), J.Nodup ∧ J.length = k ∧
      (∀ b, b ∈ J ↔ b ∈ I.map (label C I)) ∧
      (∀ i ∈ I, ∀ j ∈ I, C i j = kernel (label C I) i j) ∧
      (∀ b ∈ J, spread I w (label C I) b = s / k) := by
  have e := three_structure hs peak.weak sym h d exc m g
  obtain ⟨J,dj,cj⟩ := distinct_image (I.map (label C I))
  rw [compressed_score h.distinct h.positive dj cj e] at g
  have p : PositiveList (J.map (spread I w (label C I))) := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact spread_pos h.positive ((cj b).mp hb)
  have u : mass (J.map (spread I w (label C I))) ≤ s := by
    rw [mass,total_map]
    exact (spread_sum dj w (c := label C I) (fun i hi => (cj _).mpr (List.mem_map_of_mem hi))) ▸ m
  obtain ⟨l,_,q⟩ := score_eq hs peak p u g
  rw [List.length_map] at l
  exact ⟨J,dj,l,cj,e,fun b hb => q _ (List.mem_map_of_mem hb)⟩

end FJ.MaxDet
