import FJ.Combinatorics.MaximalDeterminants.Regular

/-!
The maximum over all sign matrices. An integer bound on the determinant
squared gives attainment without selecting an enumeration of all matrices.
-/

namespace FJ.MaxDet

variable {α β : Type}

def Integral (x : Rat) := ∃ a : Int, x = (a : Rat)

theorem Integral.add {x y : Rat} (h : Integral x) (g : Integral y) : Integral (x+y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,(Rat.intCast_add _ _).symm⟩

theorem Integral.sub {x y : Rat} (h : Integral x) (g : Integral y) : Integral (x-y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,(Rat.intCast_sub _ _).symm⟩

theorem Integral.mul {x y : Rat} (h : Integral x) (g : Integral y) : Integral (x*y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,(Rat.intCast_mul _ _).symm⟩

theorem Integral.zero : Integral 0 := ⟨0,by simp⟩
theorem Integral.one : Integral 1 := ⟨1,by simp⟩
theorem Sign.integral {x : Rat} (h : Sign x) : Integral x := by
  rcases h with rfl|rfl
  · exact Integral.one
  · exact ⟨-1,by simp⟩

theorem integral_sum {l : List α} {f : α → Rat} (h : ∀ i ∈ l, Integral (f i)) :
    Integral (total l f) := by
  induction l with
  | nil => exact Integral.zero
  | cons i l ih => exact (h i (by simp)).add (ih fun k hk => h k (by simp [hk]))

theorem integral_lap {l : List α} {f : α → Rat} {D : List α → Rat}
    (h : ∀ i ∈ l, Integral (f i)) (g : ∀ k ⊆ l, Integral (D k)) : Integral (lap f D l) := by
  induction l generalizing D with
  | nil => exact Integral.zero
  | cons i l ih =>
    rw [lap_cons]
    exact ((h i (by simp)).mul (g l (by simp))).sub (ih (fun k hk => h k (by simp [hk]))
      (fun r hr => g (i::r) (List.cons_subset_cons _ hr)))

theorem integral_minor {A : Matrix α β} {I : List α} {J : List β}
    (h : ∀ i ∈ I, ∀ j ∈ J, Integral (A i j)) : Integral (minor A I J) := by
  induction I generalizing J with
  | nil => cases J <;> first | exact Integral.one | exact Integral.zero
  | cons i I ih =>
    rw [expand]
    exact integral_lap (h i (by simp))
      (fun k hk => ih (fun l hl j hj => h l (by simp [hl]) j (hk hj)))

theorem Integral.natural {x : Rat} (h : Integral x) (a : 0 ≤ x) :
    ∃ n : Nat, x = (n : Rat) := by
  obtain ⟨z,rfl⟩ := h
  have p := Rat.intCast_nonneg.mp a
  exact ⟨z.toNat,by rw [← Rat.intCast_natCast,Int.toNat_of_nonneg p]⟩

private theorem finite_max (P : Nat → Prop) (n : Nat) (ex : ∃ t, t ≤ n ∧ P t) :
    ∃ t, t ≤ n ∧ P t ∧ ∀ k, k ≤ n → P k → k ≤ t := by
  induction n with
  | zero =>
    obtain ⟨k,h,z⟩ := ex
    exact ⟨k,h,z,fun m a _ => by omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,Nat.le_refl _,h,fun _ a _ => a⟩
    obtain ⟨k,hk,p⟩ := ex
    obtain ⟨t,ht,q,u⟩ := ih ⟨k,by grind,p⟩
    exact ⟨t,by omega,q,fun m a b => u m (by grind) b⟩

abbrev Square (v : Nat) := Matrix (Fin v) (Fin v)
def SignSquare {v : Nat} (A : Square v) := Signs A (List.finRange v) (List.finRange v)
def detSq {v : Nat} (A : Square v) := det A (List.finRange v) * det A (List.finRange v)

theorem SignSquare.bound {v : Nat} {A : Square v} (h : SignSquare A) :
    detSq A ≤ (v : Rat)^v := by
  simpa only [detSq,det,List.length_finRange] using hadamard_bound h (List.nodup_finRange v) rfl

theorem SignSquare.integer {v : Nat} {A : Square v} (h : SignSquare A) :
    ∃ k : Nat, detSq A = k ∧ k ≤ v^v := by
  have z : Integral (det A (List.finRange v)) :=
    integral_minor fun i hi j hj => (h i hi j hj).integral
  obtain ⟨k,e⟩ := (z.mul z).natural (sq_nonneg _)
  have b := h.bound
  change detSq A = (k : Rat) at e
  rw [e,← Rat.natCast_pow] at b
  exact ⟨k,e,Rat.natCast_le_natCast.mp b⟩

theorem maximum_exists (v : Nat) :
    ∃ A : Square v, SignSquare A ∧ ∀ B : Square v, SignSquare B → detSq B ≤ detSq A := by
  let P := fun t : Nat => ∃ A : Square v, SignSquare A ∧ detSq A = t
  let U : Square v := fun _ _ => 1
  have h : SignSquare U := fun _ _ _ _ => .inl rfl
  obtain ⟨k,e,b⟩ := h.integer
  obtain ⟨t,_,⟨A,p,q⟩,u⟩ := finite_max P (v^v) ⟨k,b,U,h,e⟩
  refine ⟨A,p,fun B hb => ?_⟩
  obtain ⟨l,a,g⟩ := hb.integer
  rw [q,a]
  exact Rat.natCast_le_natCast.mpr (u l g ⟨B,hb,a⟩)

noncomputable def maximizing (v : Nat) := Classical.choose (maximum_exists v)
noncomputable def D2 (v : Nat) := detSq (maximizing v)

theorem maximizing_sign (v : Nat) : SignSquare (maximizing v) :=
  (Classical.choose_spec (maximum_exists v)).1

theorem le_D2 {v : Nat} {A : Square v} (h : SignSquare A) : detSq A ≤ D2 v :=
  (Classical.choose_spec (maximum_exists v)).2 A h

theorem D2_upper {v : Nat} (h : 4 ≤ v) :
    D2 v ≤ base (v/4)^v * correction (v/4) (v%4) := by
  have u := upper_order h _ (maximizing_sign v)
  rw [Rat.pow_succ (n := 1),Rat.pow_one] at u
  exact u

theorem D2_hadamard (v : Nat) : D2 v ≤ (v : Rat)^v := (maximizing_sign v).bound

theorem D2_eq_hadamard {v : Nat} {A : Square v}
    (h : Hadamard (List.finRange v) (List.finRange v) A) : D2 v = (v : Rat)^v := by
  have e := h.2.det_sq (List.nodup_finRange v) (List.nodup_finRange v) rfl
  simp only [List.length_finRange] at e
  exact Rat.le_antisymm (D2_hadamard v) (e ▸ le_D2 (A := A) h.1)

end FJ.MaxDet
