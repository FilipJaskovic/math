import FJ.Combinatorics.MaximalDeterminants.BinaryField

/-! The complete parallel classes over a binary field. -/

namespace FJ.MaxDet.BinaryField

variable {α : Type} [BinaryField α]

def points (α : Type) [BinaryField α] := pairs (listing α) (listing α)
def slopes (α : Type) [BinaryField α] := tagged [()] (listing α)

theorem mem_point (x : α × α) : x ∈ points α := mem_pairs.mpr ⟨mem _,mem _⟩

theorem mem_slope (i : Unit ⊕ α) : i ∈ slopes α := by
  cases i
  · exact mem_left.mpr (by simp)
  · exact mem_right.mpr (mem _)

theorem points_unique (α : Type) [BinaryField α] : (points α).Nodup :=
  pairs_nodup nodup nodup

def label (d : Unit ⊕ α) (x : α × α) : α :=
  match d with
  | .inl _ => x.1
  | .inr m => x.2 + m*x.1

theorem slope_eq (m : α) (x y : α × α) :
    label (.inr m) x = label (.inr m) y ↔ (x.1+y.1)*m = x.2+y.2 := by
  rw [← sum_zero (x := label _ x),← sum_zero (x := (x.1+y.1)*m)]
  simp only [label,mul_comm (x.1+y.1),distrib]
  exact ⟨fun h => Eq.trans (by ac_rfl) h,fun h => Eq.trans (by ac_rfl) h⟩

theorem vertical {m : α} {x y : α × α} (e : x.1 = y.1)
    (g : label (.inr m) x = label (.inr m) y) : x = y := by
  rw [slope_eq,e,add_self,zero_mul] at g
  exact Prod.ext e (sum_zero.mp g.symm)

theorem transverse {i j : Unit ⊕ α} (h : i ≠ j) (x y : α × α)
    (p : label i x = label i y) (q : label j x = label j y) : x = y := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact False.elim (h (by simp))
    | inr _ => exact vertical p q
  | inr m =>
    cases j with
    | inl _ => exact vertical q p
    | inr n =>
      by_cases e : x.1 = y.1
      · exact vertical e p
      have u := cancel_mul (fun t => e (sum_zero.mp t)) (((slope_eq m x y).mp p).trans
        ((slope_eq n x y).mp q).symm)
      exact False.elim (h (congrArg Sum.inr u))

theorem chart {i j : Unit ⊕ α} (h : i ≠ j) :
    ((points α).map (fun u => (label i u,label j u))).Perm (points α) :=
  perm_of_len (nodup_map (fun x y e => transverse h x y (congrArg Prod.fst e)
    (congrArg Prod.snd e)) (points_unique _)) (fun _ _ => mem_point _) (List.length_map _)

variable [DecidableEq α]

def incidence (i : Unit ⊕ α) : Matrix (α × α) (α × α) :=
  fun x y => δ (label i x) (label i y)

theorem line_size (i : Unit ⊕ α) (x : α × α) :
    total (points α) (incidence i x) = (listing α).length := by
  have g : ∃ j, i ≠ j := by
    cases i
    · exact ⟨.inr 0,by simp⟩
    · exact ⟨.inl (),by simp⟩
  obtain ⟨j,h⟩ := g
  have t := total_perm (chart h) (fun u => δ (label i x) u.1)
  rw [total_map] at t
  refine t.trans ?_
  unfold points
  simp only [total_pairs,total_const]
  rw [mul_total,← Rat.mul_one (total (listing α) _),← total_mul,
    total_δ (l := listing α) nodup (mem (label i x)) (fun _ => 1),Rat.mul_one]

theorem meet (i j : Unit ⊕ α) (x y : α × α) :
    mm (points α) (incidence i) (transpose (incidence j)) x y =
      1 + δ i j * ((listing α).length * incidence i x y-1) := by
  unfold mm transpose
  by_cases e : i = j
  · subst j
    rw [total_congr (g := fun z => incidence i x y * incidence i x z)
      (fun z _ => by unfold incidence δ; grind),mul_total,line_size,δ_self]
    grind
  have t := total_perm (chart e) (fun u => δ (label i x,label j y) u * 1)
  rw [total_map,total_δ (points_unique _) (mem_point _) (fun _ => 1)] at t
  simp only [δ_pair,Rat.mul_one] at t
  rw [δ_zero e,Rat.zero_mul,Rat.add_zero]
  exact t

theorem line_unique {x y : α × α} (h : x ≠ y) :
    ∃ i ∈ slopes α, ∀ j ∈ slopes α, incidence j x y = δ i j := by
  have ex : ∃ i, label i x = label i y := by
    by_cases q : x.1 = y.1
    · exact ⟨.inl (),q⟩
    obtain ⟨m,e⟩ := divide (fun r => q (sum_zero.mp r)) (x.2+y.2)
    exact ⟨.inr m,(slope_eq _ _ _).mpr e⟩
  obtain ⟨i,t⟩ := ex
  refine ⟨i,mem_slope _,?_⟩
  intro j _
  by_cases e : i = j
  · subst j; rw [incidence,t,δ_self,δ_self]
  rw [δ_zero e]; exact δ_zero (fun q => h (transverse e _ _ t q))

theorem plane (α : Type) [BinaryField α] [DecidableEq α] :
    AffinePlane (points α) (slopes α) incidence (listing α).length where
  indices := tagged_nodup (by simp) nodup
  pointCount := by rw [points,length_pairs,Rat.natCast_mul]
  lineSize := fun i _ x _ => line_size i x
  meets := fun i _ j _ x _ y _ => meet i j x y
  count := by rw [slopes,length_tagged,List.length_singleton,Nat.add_comm,Rat.natCast_add]; simp
  self := fun i _ x _ => δ_self _
  direction := fun _ _ _ _ h => line_unique h

end FJ.MaxDet.BinaryField
