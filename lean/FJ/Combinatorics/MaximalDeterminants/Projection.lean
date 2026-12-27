import FJ.Combinatorics.MaximalDeterminants.QuietRows

/-! Exact elimination in a scalar multiple of an orthogonal projection. -/

namespace FJ.MaxDet

variable {α β : Type} {J K : List β} {G : Matrix β β} {n : Rat}
  {h : Nat} {i j : β} {x y : β → Rat}

structure Projection (J : List β) (G : Matrix β β) (n : Rat) (h : Nat) : Prop where
  pos : 0 < n
  symm : Symmetric G
  trace : tr J G = n*h
  sq : ∀ i ∈ J, ∀ j ∈ J, dot J (G i) (G j) = n*G i j

def FixedBy (J : List β) (G : Matrix β β) (n : Rat) (x : β → Rat) :=
  ∀ i ∈ J, dot J (G i) x = n*x i

def away (G : Matrix β β) (i : β) (x : β → Rat) (k : β) := x k-G k i/G i i*x i

theorem dot_shift (J : List β) (u v x y : β → Rat) (a b : Rat) :
    dot J (fun j => u j-a*v j) (fun j => x j-b*y j) =
      dot J u x - a*dot J v x - b*dot J u y + a*b*dot J v y := by
  simp only [dot,← mul_total,← total_sub,← total_add]
  exact total_congr fun _ _ => by grind

theorem Projection.away_eq (g : Projection J G n h) (i : β) (x : β → Rat) :
    away G i x = fun k => x k-x i/G i i*G i k := by
  funext k
  rw [away,g.symm k i]; simp only [Rat.div_def]; grind

theorem Projection.shrink (g : Projection J G n (h+1)) (hi : i ∈ J) (p : 0 < G i i) :
    Projection J (schur G i i) n h := by
  refine ⟨g.pos,g.symm.schur i,?_,?_⟩
  · have d (k : β) : schur G i i k k = G k k - (G i k*G i k)*(G i i)⁻¹ := by
      rw [schur,g.symm k i]; grind
    rw [tr,total_congr (fun k _ => d k),total_sub,total_mul,
      show total J (fun k => G k k) = n*((h+1 : Nat) : Rat) from g.trace,
      show total J (fun k => G i k*G i k) = n*G i i from g.sq i hi i hi,
      Rat.natCast_add,Rat.natCast_ofNat]
    grind
  intro k hk l hl
  change dot J (fun j => G k j-G k i/G i i*G i j) (fun j => G l j-G l i/G i i*G i j) = _
  rw [dot_shift,g.sq k hk l hl,g.sq i hi l hl,g.sq k hk i hi,g.sq i hi i hi,schur,g.symm l i]
  grind

theorem Projection.remove (g : Projection J G n h) (hi : i ∈ J) (p : 0 < G i i)
    (u : FixedBy J G n x) : FixedBy J (schur G i i) n (away G i x) := by
  intro k hk
  rw [g.away_eq]
  change dot J (fun j => G k j-G k i/G i i*G i j) _ = _
  rw [dot_shift,u k hk,u i hi,g.sq k hk i hi,g.sq i hi i hi,g.symm k i]
  grind

theorem Projection.pair (g : Projection J G n h) (hi : i ∈ J) (p : 0 < G i i)
    (u : FixedBy J G n x) (v : FixedBy J G n y) :
    dot J (away G i x) (away G i y) / n = dot J x y/n - y i/G i i * x i := by
  have := g.pos
  rw [g.away_eq,g.away_eq,dot_shift,v i hi,dot_comm J x (G i),u i hi,g.sq i hi i hi]
  grind

theorem Projection.diagonal (g : Projection J G n h) (hi : i ∈ J) : 0 ≤ G i i := by
  apply Rat.le_of_mul_le_mul_left _ g.pos
  rw [Rat.mul_zero,← g.sq i hi i hi]
  exact dot_nonneg _ _

theorem Projection.pivot_exists (g : Projection J G n (h+1)) : ∃ i ∈ J, 0 < G i i := by
  apply Classical.byContradiction
  intro t
  have q := total_mono (l := J) (f := fun i => G i i) (g := fun _ => 0)
    (fun i hi => Rat.not_lt.mp (fun r => t ⟨i,hi,r⟩))
  rw [show total J (fun i => G i i) = _ from g.trace,total_const,Rat.mul_zero] at q
  exact Rat.not_le.mpr (Rat.mul_pos g.pos (Rat.natCast_pos.mpr (by omega))) q

theorem Projection.trivial (g : Projection J G n 0) (u : FixedBy J G n x) :
    ∀ i ∈ J, x i = 0 := by
  have t := g.trace
  rw [Rat.natCast_ofNat,Rat.mul_zero] at t
  intro i hi
  have w := (total_zero_iff (l := J) (f := fun k => G k k) (fun _ hk => g.diagonal hk)).mp t
  have p := g.sq i hi i hi
  rw [w i hi,Rat.mul_zero] at p
  have b := dot_zero p
  have e := u i hi
  rw [dot,total_congr (g := fun _ => 0) (fun j hj => by rw [b j hj,Rat.zero_mul])] at e
  have v : n*x i = 0 := by simpa using e.symm
  exact (Rat.mul_eq_zero.mp v).resolve_left (Rat.ne_of_gt g.pos)

end FJ.MaxDet
