import FJ.Combinatorics.MaximalDeterminants.Finite

/-!
The determinant by expansion in the first row. The same definition handles
rectangular row and column selections. The functions supplied to the expansion
are defined on lists so that signs are intrinsic to the order of selection.
-/

namespace FJ.MaxDet

variable {α β γ : Type}

abbrev Matrix (α β : Type) := α → β → Rat

def transpose (A : Matrix α β) : Matrix β α := fun j i => A i j

def lap (f : α → Rat) (D : List α → Rat) : List α → Rat
  | [] => 0
  | x :: t => f x * D t - lap f (fun u => D (x :: u)) t

@[simp] theorem lap_nil (f : α → Rat) (D : List α → Rat) : lap f D [] = 0 := rfl
theorem lap_cons (f : α → Rat) (D : List α → Rat) (i : α) (l : List α) :
    lap f D (i :: l) = f i * D l - lap f (fun u => D (i :: u)) l := rfl

theorem lap_congr {f g : α → Rat} {D E : List α → Rat} {l : List α}
    (h : ∀ i ∈ l, f i = g i) (e : ∀ u ⊆ l, D u = E u) :
    lap f D l = lap g E l := by
  induction l generalizing D E with
  | nil => rfl
  | cons i l ih =>
    rw [lap_cons, lap_cons, h i (by simp), e l (by simp)]
    congr 1
    apply ih (by grind)
    intro k s
    exact e (i :: k) (List.cons_subset_cons i s)

theorem lap_zero {f : α → Rat} (D : List α → Rat) {l : List α}
    (h : ∀ i ∈ l, f i = 0) : lap f D l = 0 := by
  induction l generalizing D with
  | nil => rfl
  | cons i l ih =>
    rw [lap_cons,h i (by simp),ih _ (by grind)]
    simp [Rat.sub_self]

theorem lap_zero_right (f : α → Rat) (l : List α) :
    lap f (fun _ => 0) l = 0 := by
  induction l <;> simp [lap_cons, *,Rat.sub_self]

theorem lap_smul (f : α → Rat) (D : List α → Rat) (c : Rat) (l : List α) :
    lap f (fun k => c * D k) l = c * lap f D l := by
  induction l generalizing D with
  | nil => simp
  | cons a l ih =>
    rw [lap_cons, lap_cons, ih (fun k => D (a::k))]; grind

theorem lap_linear (f g : α → Rat) (D : List α → Rat) (c d : Rat) (l : List α) :
    lap (fun i => c * f i + d * g i) D l = c * lap f D l + d * lap g D l := by
  induction l generalizing D with
  | nil => simp [Rat.zero_add]
  | cons a l ih => simp only [lap_cons,ih]; grind

theorem lap_linear_right (f : α → Rat) (D E : List α → Rat) (c d : Rat) (l : List α) :
    lap f (fun k => c * D k + d * E k) l = c * lap f D l + d * lap f E l := by
  induction l generalizing D E with
  | nil => simp [Rat.zero_add]
  | cons a l ih =>
    simp only [lap_cons]
    rw [ih (fun k => D (a::k)) (fun k => E (a::k))]; grind

theorem lap_sub (f : α → Rat) (D E : List α → Rat) (l : List α) :
    lap f (fun k => D k - E k) l = lap f D l - lap f E l := by
  induction l generalizing D E with
  | nil => simp [Rat.sub_self]
  | cons a l ih =>
    simp only [lap_cons]
    rw [ih (fun k => D (a::k)) (fun k => E (a::k))]; grind

theorem lap_swap (f g : α → Rat) (D : List α → Rat) (l : List α) :
    lap f (lap g D) l = -lap g (lap f D) l := by
  induction l generalizing D with
  | nil => simp
  | cons i l ih =>
    simp only [lap_cons,lap_sub,lap_smul]
    rw [ih (fun u => D (i::u))]
    grind

theorem lap_comm (f : α → Rat) (g : β → Rat) (D : List α → List β → Rat)
    (l : List α) (k : List β) :
    lap f (fun u => lap g (D u) k) l = lap g (fun t => lap f (fun u => D u t) l) k := by
  induction l generalizing D with
  | nil => simp [lap_zero_right]
  | cons i l ih =>
    simp only [lap_cons, lap_sub, lap_smul]
    rw [ih (fun u => D (i::u))]

def volume : List (β → Rat) → List β → Rat
  | [], l => if l.isEmpty then 1 else 0
  | f :: v, l => lap f (volume v) l

theorem volume_cons (f : β → Rat) (v : List (β → Rat)) (l : List β) :
    volume (f :: v) l = lap f (volume v) l := rfl

def minor (A : Matrix α β) (I : List α) (J : List β) := volume (I.map A) J
def det (A : Matrix α α) (I : List α) := minor A I I

@[simp] theorem minor_empty (A : Matrix α β) : minor A [] [] = 1 := rfl
@[simp] theorem minor_nil_cons (A : Matrix α β) (j : β) (J : List β) :
    minor A [] (j::J) = 0 := rfl
@[simp] theorem minor_cons_nil (A : Matrix α β) (i : α) (I : List α) :
    minor A (i::I) [] = 0 := rfl
@[simp] theorem det_nil (A : Matrix α α) : det A [] = 1 := rfl

theorem expand (A : Matrix α β) (i : α) (I : List α) (J : List β) :
    minor A (i::I) J = lap (A i) (minor A I) J := rfl

theorem minor_congr {A B : Matrix α β} {I : List α} {J : List β}
    (h : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j) : minor A I J = minor B I J := by
  induction I generalizing J with
  | nil => rfl
  | cons i I ih =>
    rw [expand, expand]
    apply lap_congr (h i (by simp))
    exact fun u hu => ih fun x hx y hy => h x (by simp [hx]) y (hu hy)

theorem expand_column (A : Matrix α β) (I : List α) (j : β) (J : List β) :
    minor A I (j::J) = lap (fun i => A i j) (fun u => minor A u J) I := by
  induction I generalizing J with
  | nil => rfl
  | cons i I ih =>
    rw [expand,lap_cons,lap_cons]
    congr 1
    simp only [ih,expand A i]
    exact lap_comm (A i) (fun u => A u j) (fun l k => minor A k l) J I

theorem minor_transpose (A : Matrix α β) (I : List α) (J : List β) :
    minor (transpose A) J I = minor A I J := by
  induction I generalizing J with
  | nil => cases J <;> rfl
  | cons i I ih =>
    rw [expand_column,expand,show (fun u => minor (transpose A) u I) = minor A I from funext ih]
    rfl

theorem det_transpose (A : Matrix α α) (I : List α) : det (transpose A) I = det A I :=
  minor_transpose _ _ _

theorem volume_linear (P U : List (β → Rat)) (f g : β → Rat) (c d : Rat) (J : List β) :
    volume (P ++ (fun j => c * f j + d * g j) :: U) J =
      c * volume (P ++ f :: U) J + d * volume (P ++ g :: U) J := by
  induction P generalizing J with
  | nil => exact lap_linear f g (volume U) c d J
  | cons r P ih =>
    simp only [List.cons_append,volume_cons]
    rw [show volume (P ++ (fun j => c * f j + d * g j) :: U) =
      fun k => c * volume (P ++ f :: U) k + d * volume (P ++ g :: U) k from funext ih]
    exact lap_linear_right r _ _ c d J

theorem volume_zero (P U : List (β → Rat)) (J : List β) :
    volume (P ++ (fun _ => 0) :: U) J = 0 := by
  have e := volume_linear P U (fun _ => 0) (fun _ => 0) 0 0 J
  simpa [Rat.add_zero] using e

theorem volume_sum (P U : List (β → Rat)) (K : List γ) (c : γ → Rat)
    (f : γ → β → Rat) (J : List β) :
    volume (P ++ (fun j => total K (fun k => c k * f k j)) :: U) J =
    total K (fun k => c k * volume (P ++ f k :: U) J) := by
  induction K with
  | nil => exact volume_zero P U J
  | cons a K ih =>
    have e := volume_linear P U (f a) (fun j => total K (fun k => c k * f k j)) (c a) 1 J
    simpa [ih] using e

theorem swap_rows (A : Matrix α β) (i j : α) (I : List α) (J : List β) :
    minor A (i::j::I) J = -minor A (j::i::I) J :=
  lap_swap (A i) (A j) (minor A I) J

/-- A permutation changes all minors with those row labels by the same sign. -/
theorem row_perm {I T : List α} (e : I.Perm T) :
    ∃ c : Rat, c * c = 1 ∧ ∀ {γ : Type} (A : Matrix α γ) (J : List γ), minor A I J = c * minor A T J := by
  induction e with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons a _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨c,hc,fun {_} A J => ?_⟩
    rw [expand, expand, funext (h A), lap_smul]
  | swap a b I => exact ⟨-1, by grind, fun {_} A J => by rw [swap_rows]; grind⟩
  | trans _ _ h g =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := g
    refine ⟨a*b,by grind,fun {_} A J => ?_⟩
    rw [ea,eb,Rat.mul_assoc]

theorem simultaneous_perm {I T : List α} (e : I.Perm T) (A : Matrix α α) :
    det A I = det A T := by
  -- Apply the same swaps to the columns and the rows.
  obtain ⟨c,hc,h⟩ := row_perm e
  unfold det
  rw [h A I, ← minor_transpose A T I, h (transpose A) T, minor_transpose,
      ← Rat.mul_assoc, hc, Rat.one_mul]

theorem minor_duplicate (A : Matrix α β) {I : List α} (h : ¬ I.Nodup) (J : List β) :
    minor A I J = 0 := by
  induction I generalizing J with
  | nil => simp at h
  | cons i I ih =>
    by_cases hi : i ∈ I
    · obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hi
      have ep : (i :: (p ++ i :: q)).Perm (i::i::(p ++ q)) :=
        .cons _ List.perm_middle
      obtain ⟨c,_,e⟩ := row_perm ep
      have z := swap_rows A i i (p ++ q) J
      rw [e A J]
      have : minor A (i::i::(p ++ q)) J = 0 := by grind
      rw [this,Rat.mul_zero]
    · have hI : ¬ I.Nodup := by simp [hi] at h; exact h
      rw [expand,show minor A I = (fun _ => 0) from funext (ih hI),lap_zero_right]

theorem det_id [DecidableEq α] {I : List α} (d : I.Nodup) : det δ I = 1 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp d
    unfold det at *
    rw [expand,lap_cons,δ_self, ih hd, lap_zero _ (by
      intro j hj; exact δ_zero (by grind))]
    grind

end FJ.MaxDet
