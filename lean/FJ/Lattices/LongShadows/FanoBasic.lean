import FJ.Lattices.LongShadows.Algebra

/-!
# Finite data for completing triangles

A relation is a list of positions whose labels add to zero. Positions
may be repeated, and an active position used twice cancels. Leading
lists have no repeated positions. We keep the relation abstract so that
the argument applies directly to the sum of axes modulo the lattice.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano

variable {α : Type} {k : Nat}

/-- The positions in a list of triangles, in block order. -/
def triples (t : Fin k → Fin 3 → α) : List α :=
  (List.finRange k).flatMap fun i => [t i 0, t i 1, t i 2]

/-- The selected positions in a list of sevens, in block order. -/
def mask (f : Fin k → Fin 7 → α) (s : Fin k → Fin 7 → Bool) : List α :=
  (List.finRange k).flatMap fun i => ((List.finRange 7).filter (s i)).map (f i)

/-- The leading lists supplied by the lattice, with their triangle
decompositions, single replacements, flip identities and selector. -/
structure System (α : Type) [DecidableEq α] (k : Nat) where
  active : α → Prop
  lead : List α → Prop
  rel : List α → Prop
  exists_lead : ∃ T, lead T
  active_iff : ∀ v, active v ↔ ∃ T, lead T ∧ v ∈ T
  lead_spec : ∀ {T}, lead T → T.Nodup ∧ T.length = 3 * k
  bound : ∀ s : List α, s.Nodup → (∀ v ∈ s, active v) → s.length ≤ 7 * k
  lead_perm : ∀ {T T' : List α}, T.Perm T' → lead T → lead T'
  rel_perm : ∀ {s t : List α}, s.Perm t → rel s → rel t
  rel_nil : rel []
  rel_cancel : ∀ {s t}, rel s → (rel (s ++ t) ↔ rel t)
  rel_double : ∀ v, active v → rel [v, v]
  triangles : ∀ {T}, lead T → ∃ t : Fin k → Fin 3 → α, T.Perm (triples t) ∧
    ∀ s, s ⊆ T → s.Nodup → (rel s ↔ ∀ i j j', t i j ∈ s ↔ t i j' ∈ s)
  replace : ∀ {T}, lead T → ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T,
    [u, v, w].Nodup → rel [u, v, w] →
      ∃ p q, p ∉ T ∧ q ∉ T ∧ lead (p :: q :: T.filter (fun t => decide (t ≠ u ∧ t ≠ v)))
  flip : ∀ s : List α, s.Nodup → (∀ v ∈ s, active v) → rel s → ∀ {T}, lead T →
    (s.filter fun x => decide (x ∉ T)).length % 2 = 0
  selector : ∀ D : List α, D.Nodup → (∀ v ∈ D, active v) → D.length = 4 * k →
    (∀ s, s ⊆ D → s.Nodup → rel s → s.length % 2 = 0) →
      ∃ T, lead T ∧ ∀ x ∈ T, x ∉ D

end FJ.Lattices.LongShadows.IntLattice.Fano
