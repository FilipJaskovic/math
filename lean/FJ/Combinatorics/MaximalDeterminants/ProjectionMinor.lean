import FJ.Combinatorics.MaximalDeterminants.Projection

/-! A positive principal minor and a bordered determinant identity
for the inner product of any two vectors in the image. -/

namespace FJ.MaxDet

variable {β : Type} {J K : List β} {G : Matrix β β} {n : Rat}
  {h : Nat} {i j : β} {x y : β → Rat}

def lastIndex (K : List β) := K.map some ++ [none]

def fringe (G : Matrix β β) (x y : β → Rat) (c : Rat) : Matrix (Option β) (Option β)
  | some i,some j => G i j
  | some i,none => x i
  | none,some j => y j
  | none,none => c

theorem Projection.fringe_step (g : Projection J G n h) (i : β)
    (x y : β → Rat) (c : Rat) :
    schur (fringe G x y c) (some i) (some i) =
      fringe (schur G i i) (away G i x) (away G i y) (c-y i/G i i*x i) := by
  funext k l
  cases k <;> cases l <;> simp only [schur,fringe,away]
  rename_i l; rw [g.symm i l]; simp only [Rat.div_def]; grind

theorem Projection.minor (g : Projection J G n h) :
    ∃ K : List β, K ⊆ J ∧ K.length = h ∧ K.Nodup ∧ PD G K ∧
      ∀ x y, FixedBy J G n x → FixedBy J G n y → ∀ c,
        det (fringe G x y c) (lastIndex K) = det G K*(c-dot J x y/n) := by
  induction h generalizing G with
  | zero =>
    refine ⟨[],by simp,rfl,by simp,True.intro,?_⟩
    intro x y u _ c
    have e : dot J x y = 0 := by
      rw [dot,total_congr (g := fun _ => 0) (fun j hj => by rw [g.trivial u j hj,Rat.zero_mul])]
      simp
    rw [e,det_nil]
    simp only [lastIndex,List.map_nil,List.nil_append,det,expand,fringe,lap_cons,lap_nil,minor_empty]
    grind
  | succ h ih =>
    obtain ⟨i,hi,p⟩ := g.pivot_exists
    obtain ⟨K,t,r,d,v,w⟩ := ih (g.shrink hi p)
    have z := Rat.ne_of_gt p
    have m : i ∉ K := by
      intro q
      have u := v.diagonal (g.symm.schur i) q
      rw [schur,show G i i/G i i*G i i = G i i by grind] at u; grind
    refine ⟨i::K,List.cons_subset.mpr ⟨hi,t⟩,by simp [r],List.nodup_cons.mpr ⟨m,d⟩,
      (pd_cons G i K).mpr ⟨p,v⟩,?_⟩
    intro x y u e c
    have l := w _ _ (g.remove hi p u) (g.remove hi p e) (c-y i/G i i*x i)
    rw [g.pair hi p u e] at l
    rw [show lastIndex (i::K) = some i :: lastIndex K by simp [lastIndex],
      det,pivot _ _ _ _ _ (show fringe G x y c (some i) (some i) ≠ 0 from z),
      g.fringe_step,← det,l,fringe]
    conv => rhs; rw [det,pivot G i i K K z,← det]
    grind

theorem Projection.minor_bound (g : Projection J G n h) (d : ∀ i ∈ J, G i i = (h : Rat)) :
    ∃ K : List β, K ⊆ J ∧ K.length = h ∧ K.Nodup ∧ 0 < det G K ∧ det G K ≤ (h : Rat)^h ∧
      ∀ x y, FixedBy J G n x → FixedBy J G n y →
        det (fringe G x y 0) (lastIndex K) = -(det G K*(dot J x y/n)) := by
  obtain ⟨K,b,l,u,p,t⟩ := g.minor
  refine ⟨K,b,l,u,p.det_pos,?_,?_⟩
  · have v := p.hadamard g.symm
    rw [prod_congr (g := fun _ => (h : Rat)) (fun i hi => d i (b hi)),prod_const,l] at v
    exact v
  intro x y a e
  rw [t x y a e]; grind

end FJ.MaxDet
