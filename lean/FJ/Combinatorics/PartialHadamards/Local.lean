import FJ.Combinatorics.PartialHadamards.LocalPoints

/-!
# Width 28: reduction of the rank-two count

These are the two finite tests on projective points. Only the original
candidate signs occur in them. Neither the points nor the signs in a
pool are required to be mutually orthogonal.
-/
namespace FJ.Combinatorics.PartialHadamards.Local

open FJ.Lattices.LongShadows ModCode

/-- Finite pool bounds to be checked for the five-row code. -/
structure PlaneChecks (C : Code) : Prop where
  pairs : ∀ x y, Candidate C x → Candidate C y → point C x ≠ point C y →
    2 ≤ (pool C (point C x)).length → 2 ≤ (pool C (point C y)).length →
    (pool C (point (point C x) y)).length ≤ 9
  triple : ∀ x y, Candidate C x → Candidate C y →
    3 ≤ (pool C (point C x)).length → (pool C (point (point C x) y)).length ≤ 9

variable {C D : Code} {x y : Row}

private theorem repeated {x y : Row} (hx : Candidate C x) (hy : Candidate C y)
    (hne : x ≠ y) (he : point C x = point C y) : 2 ≤ (pool C (point C x)).length := by
  have hn : [x,y].Nodup := by simp [hne]
  apply hn.length_le_of_subset
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact pool_mem.mpr ⟨hx, point_self _ _⟩
  · obtain rfl := List.mem_singleton.mp hz
    rw [he]
    exact pool_mem.mpr ⟨hy, point_self _ _⟩

/-- Ten candidates force one of the tested configurations. Erase one
member of a repeated pair. Among the remaining nine there is another
pair, either at a second point or completing a triple at the first one. -/
theorem plane_bound (hC : C.IsCode) (checks : PlaneChecks C)
    (hc : C ≤ D) (hi : D.index C ≤ 49) : (pool C D).length ≤ 9 := by
  classical
  let xs := pool C D
  have hn : xs.Nodup := pool_nodup C D
  have hs : ∀ x ∈ xs, x ∈ D := fun _ h => (pool_mem.mp h).2
  have ho : ∀ x ∈ xs, x ∉ C := fun _ h => (pool_mem.mp h).1.outside hC
  apply Nat.le_of_not_gt
  intro hl
  change 9 < xs.length at hl
  obtain ⟨x, hx, y, hy, hxy, he⟩ := repetition hi hs ho hn (by omega)
  have he' : (xs.erase y).length > 8 := by
    rw [List.length_erase, if_pos hy]
    exact Nat.lt_sub_of_add_lt hl
  obtain ⟨z, hz, w, hw, hzw, hf⟩ := repetition hi
    (fun z hz => hs z (List.mem_of_mem_erase hz))
    (fun z hz => ho z (List.mem_of_mem_erase hz)) (hn.erase y) he'
  have hz' := List.mem_of_mem_erase hz
  have hw' := List.mem_of_mem_erase hw
  have cx := (pool_mem.mp hx).1
  have cy := (pool_mem.mp hy).1
  have cz := (pool_mem.mp hz').1
  have cw := (pool_mem.mp hw').1
  by_cases h : point C z = point C x
  · have h3 : 3 ≤ (pool C (point C x)).length := by
      have hyz : y ≠ z := fun e => (hn.not_mem_erase (a := y)) (e.symm ▸ hz)
      have hyw : y ≠ w := fun e => (hn.not_mem_erase (a := y)) (e.symm ▸ hw)
      have hnd : [y,z,w].Nodup := by simp [hyz, hyw, hzw]
      apply hnd.length_le_of_subset
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · rw [he]; exact pool_mem.mpr ⟨cy, point_self _ _⟩
      · rw [← h]; exact pool_mem.mpr ⟨cz, point_self _ _⟩
      · rw [← h, hf]; exact pool_mem.mpr ⟨cw, point_self _ _⟩
    by_cases hsub : ∀ u ∈ xs, u ∈ point C x
    · have hsmall : xs ⊆ pool C (point (point C x) x) :=
        fun u hu => pool_mem.mpr ⟨(pool_mem.mp hu).1, point_base _ _ (hsub u hu)⟩
      exact Nat.not_lt_of_ge (Nat.le_trans (hn.length_le_of_subset hsmall)
        (checks.triple x x cx cx h3)) hl
    obtain ⟨u, hu⟩ := Classical.not_forall.mp hsub
    obtain ⟨hu, hne⟩ := Classical.not_imp.mp hu
    have hh := checks.triple x u cx (pool_mem.mp hu).1 h3
    rw [← plane_eq hc (hs x hx) (ho x hx) (hs u hu) hne hi] at hh
    exact Nat.not_lt_of_ge hh hl
  · have hne := mt (same_point (ho z hz')).mpr h
    have hh := checks.pairs x z cx cz (Ne.symm h)
      (repeated cx cy hxy he) (repeated cz cw hzw hf)
    rw [← plane_eq hc (hs x hx) (ho x hx) (hs z hz') hne hi] at hh
    exact Nat.not_lt_of_ge hh hl

/-- Retention translates the geometric bound into a bound on code gains. -/
theorem rank_two (hC : C.IsCode) (checks : PlaneChecks C)
    (hD : D.IsCode) (hret : rows C ⊆ rows D) (hi : C.index D ≤ 49) :
    D.t ≤ C.t + 9 := by
  have hh : (D.add C).index C ≤ 49 := by
    rw [D.index_add _ (by decide), index_symm (by decide) hD.selfDual hC.selfDual]
    exact hi
  rw [gain_eq_pool hC hD hret]
  exact Nat.add_le_add_left (Nat.le_trans ((pool_nodup C D).length_le_of_subset
    (pool_mono (D.le_add_left C)))
      (plane_bound hC checks (D.le_add_right C) hh)) _

end FJ.Combinatorics.PartialHadamards.Local
