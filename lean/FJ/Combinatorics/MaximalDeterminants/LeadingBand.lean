import FJ.Combinatorics.MaximalDeterminants.BandEquivalence

/-! Theorem D. The two sharp and two relaxed cutoffs select the same matrices. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {H : Matrix α β} {n x y : Rat}

def Leading (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :=
  WithinTwo I J H ∨ PairForm I J H n

omit [DecidableEq α] [DecidableEq β] in
theorem AtValue.order (v : AtValue I J H y) (p : 0 ≤ x) (q : x ≤ y) :
    x*x ≤ det (normalizedGram J H) I := by
  rw [v]; exact mul_mono p p q q

omit [DecidableEq α] [DecidableEq β] in
theorem AtValue.unique (v : AtValue I J H x) (w : AtValue I J H y)
    (p : 0 ≤ x) (q : 0 ≤ y) : x = y := by
  rw [AtValue] at v w
  exact Rat.le_antisymm (sq_le (by grind) q) (sq_le (by grind) p)

theorem Leading.values (v : Leading I J H n) (g : Shape I J H n) :
    AtValue I J H 1 ∨ AtValue I J H (lone n) ∨ AtValue I J H (minorPair n) ∨
    (AtValue I J H (matchingValue n (J.length/4)) ∧ PairForm I J H n) ∨
    AtValue I J H (endpoint n) := by
  rcases v with w|t
  · have s := w.value g; grind
  exact .inr (.inr (.inr (.inl ⟨t.value g,t⟩)))

theorem Leading.lower (v : Leading I J H n) (g : Shape I J H n) :
    endpoint n*endpoint n ≤ det (normalizedGram J H) I := by
  obtain ⟨a,b,c,d,e⟩ := g.ordering
  rcases v.values g with t|t|t|⟨t,_⟩|t <;> exact t.order (Rat.le_of_lt a) (by grind)

theorem Shape.fourth_iff (g : Shape I J H n) :
    AtValue I J H (matchingValue n (J.length/4)) ↔ PairForm I J H n := by
  refine ⟨fun v => ?_,fun t => t.value g⟩
  obtain ⟨a,b,c,d,e⟩ := g.ordering
  have f := v.order (Rat.le_of_lt a) (Rat.le_of_lt b)
  rcases g.classify (.inl (log_from_linear g.large f)) with w|t
  · rcases w.value g with w|w|w|w <;> have := v.unique w (by grind) (by grind) <;> grind
  exact t.pairForm

theorem Shape.theoremD (g : Shape I J H n) :
    (endpoint n*endpoint n ≤ det (normalizedGram J H) I ↔ Leading I J H n) ∧
    (Q I J H n ≤ 16*n ↔ Leading I J H n) ∧
    (LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n) ↔ Leading I J H n) ∧
    (Q I J H n < 16*(n+4) ↔ Leading I J H n) := by
  have f (v : High I J H n) : Leading I J H n :=
    (g.classify v).imp id Tight.pairForm
  have e (v : Leading I J H n) : LogLE (det (normalizedGram J H) I)⁻¹ (cutoff n) :=
    log_from_linear g.large (v.lower g)
  have w (v : Leading I J H n) : Q I J H n ≤ 16*n :=
    g.low_error.mpr (g.classify (.inl (e v)))
  exact ⟨⟨fun s => f (.inl (log_from_linear g.large s)),fun v => v.lower g⟩,
    ⟨fun s => f (.inr (by grind)),w⟩,⟨fun s => f (.inl s),e⟩,
    ⟨fun s => f (.inr s),fun v => by have := w v; grind⟩⟩

end FJ.MaxDet.Band
