import FJ.Combinatorics.MaximalDeterminants.SkewSeed
import FJ.Combinatorics.MaximalDeterminants.Tournament

/-! Skew conference matrices and their cores. The extra index is the point at infinity. -/

namespace FJ.MaxDet

variable {α : Type}

structure Skew [DecidableEq α] (I : List α) (C : Matrix α α) : Prop where
  skew : ∀ i ∈ I, ∀ j ∈ I, C i j = -C j i
  off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sign (C i j)
  gramEq : Orthogonal I I C (I.length-1)

namespace Design

def extend (I : List α) : List (Option α) := none :: I.map some

@[simp] theorem star_mem (I : List α) : none ∈ extend I := by simp [extend]

@[simp] theorem vertex_mem {i : α} {I : List α} : some i ∈ extend I ↔ i ∈ I := by
  simp [extend]

@[simp] theorem length_extend (I : List α) : (extend I).length = I.length+1 := by
  simp [extend]

theorem extend_unique {I : List α} (d : I.Nodup) : (extend I).Nodup :=
  List.nodup_cons.mpr ⟨by simp,nodup_map (by simp) d⟩

theorem total_extend (I : List α) (f : Option α → Rat) :
    total (extend I) f = f none + total I (fun i => f (some i)) := by
  rw [extend,total_cons,total_map]

def complete (B : Matrix α α) : Matrix (Option α) (Option α)
  | none, none => 0
  | none, some _ => -1
  | some _, none => 1
  | some i, some j => B i j

def remove (C : Matrix (Option α) (Option α)) : Matrix α α :=
  fun i j => C (some i) (some j)

def Normal (I : List α) (C : Matrix (Option α) (Option α)) : Prop :=
  ∀ i ∈ I, C (some i) none = 1

variable [DecidableEq α] {I : List α} {B : Matrix α α} {C : Matrix (Option α) (Option α)}

theorem delta_total (d : I.Nodup) {i : α} (hi : i ∈ I) : total I (δ i) = 1 := by
  simpa only [Rat.mul_one] using total_δ d hi (fun _ => 1)

theorem sum_delta (d : I.Nodup) {i : α} (hi : i ∈ I) : total I (fun j => δ j i) = 1 := by
  rw [total_congr (g := δ i) (fun _ _ => δ_symm _ _),delta_total d hi]

theorem core_skew (h : SkewCore I B) : Skew (extend I) (complete B) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj
    cases i <;> cases j <;> simp only [vertex_mem,complete] at *
    · decide
    · decide
    · exact h.skew _ hi _ hj
  · intro i hi j hj n
    cases i <;> cases j <;> simp only [vertex_mem,complete,ne_eq,Option.some.injEq] at *
    · exact False.elim (n trivial)
    · exact .inr rfl
    · exact .inl rfl
    · exact h.off _ hi _ hj n
  intro i hi j hj
  rw [gram,mm,total_extend,length_extend,Rat.natCast_add,Rat.natCast_ofNat]
  cases i <;> cases j <;> simp only [vertex_mem,transpose,complete] at *
  · rw [total_const,δ_self]; grind
  · rw [mul_total,h.null _ hj,δ_zero (by simp)]; grind
  · rw [total_mul,h.null _ hi,δ_zero (by simp)]; grind
  · rw [show total I (fun k => B _ k * B _ k) = _ from h.gramEq _ hi _ hj]
    simp only [δ,Option.some.injEq]; grind

theorem skew_core (h : Skew (extend I) C) (f : Normal I C) : SkewCore I (remove C) := by
  have v (i : α) (hi : i ∈ I) := vertex_mem.mpr hi
  refine ⟨fun _ hi _ hj => h.skew _ (v _ hi) _ (v _ hj),
    fun _ hi _ hj n => h.off _ (v _ hi) _ (v _ hj) (by simp [n]),?_,?_⟩
  · intro i hi
    have e := h.gramEq _ (v _ hi) _ (star_mem I)
    have z := h.skew _ (star_mem I) _ (star_mem I)
    rw [gram,mm,total_extend,δ_zero (by simp),Rat.mul_zero] at e
    unfold transpose at e
    rw [total_congr (l := I) (g := fun j => C (some i) (some j) * (-1))
      (fun j hj => by rw [h.skew _ (star_mem I) _ (v _ hj),f j hj]),total_mul] at e
    have t : C none none = 0 := by grind
    rw [t] at e
    unfold remove; grind
  · intro i hi j hj
    have e := h.gramEq _ (v _ hi) _ (v _ hj)
    rw [gram,mm,total_extend,length_extend,Rat.natCast_add,Rat.natCast_ofNat] at e
    simp only [transpose,f i hi,f j hj,δ,Option.some.injEq] at e
    unfold gram mm transpose remove δ; grind

end Design

variable [DecidableEq α] {I : List α} {C : Matrix α α}

theorem Skew.self (h : Skew I C) {i : α} (hi : i ∈ I) : C i i = 0 := by
  have := h.skew i hi i hi; grind

theorem Skew.conjugate (h : Skew I C) {s : α → Rat} (g : ∀ i ∈ I, Sign (s i)) :
    Skew I (fun i j => s i*C i j*s j) := by
  refine ⟨?_,fun i hi j hj t => ((g _ hi).mul (h.off i hi j hj t)).mul (g _ hj),?_⟩
  · intro i hi j hj
    have := h.skew i hi j hj; grind
  intro i hi j hj
  unfold gram mm transpose
  rw [total_congr (g := fun k => (s i*s j)*(C i k*C j k)) (fun k hk => by
    have := (g k hk).square; grind),mul_total]
  change s i*s j * gram I C i j = _
  rw [h.gramEq i hi j hj]
  by_cases z : i = j
  · subst j; rw [(g i hi).square,Rat.one_mul]
  rw [δ_zero z]; grind

end FJ.MaxDet
