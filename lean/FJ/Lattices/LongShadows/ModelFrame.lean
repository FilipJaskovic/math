import FJ.Lattices.LongShadows.ModelCode

/-!
# Recognizing a rank-23 frame

These are the data recovered in §11.  Only the three coordinate planes
of the seven are needed, and their lifts need no prescribed coordinates
on the eights.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n : Nat}

/-- The first seven axes are indexed by the nonzero labels 1, …, 7. -/
def v (i : Fin 7) : Fin 23 := ⟨i.val, by omega⟩

/-- The nonzero positions of the first eight, after its axis at index 7. -/
def aPos (i : Fin 7) : Fin 23 := ⟨8 + i.val, by omega⟩

/-- The nonzero positions of the second eight, after its axis at index 15. -/
def bPos (i : Fin 7) : Fin 23 := ⟨16 + i.val, by omega⟩

def InSpan (a : Fin 23 → RatVec n) (x : RatVec n) : Prop :=
  ∃ c : RatVec 23, x = linCombRat c a

structure Frame (L : IntLattice n) (w : IntVec n) (a : Fin 23 → RatVec n) : Prop where
  orth : ∀ i j, L.dotQ (a i) (a j) = if i = j then 1 else 0
  doubles : ∀ j, ∃ p, ofInt p = smulRat 2 (a j)
  line : ∀ i j k : Fin 7, (i.val + 1) ^^^ (j.val + 1) = k.val + 1 →
    ∃ p, ofInt p = addRat (addRat (a (v i)) (a (v j))) (a (v k))
  first : ∀ i : Fin 7, ∃ p, ofInt p = addRat (addRat (a (v i)) (a 7)) (a (aPos i))
  second : ∀ i : Fin 7, ∃ p, ofInt p = addRat (addRat (a (v i)) (a 15)) (a (bPos i))
  coord : ∀ j, L.dotQ (ofInt w) (a j) = (W j : Rat)
  eightMask : ∀ i : Fin 5, 3 ≤ i.val → ∃ p, L.IsPart w p ∧ InSpan a (ofInt p) ∧
    ∀ j, ∃ h : Int, 2 * L.dotQ (ofInt p) (a j) = (h : Rat) ∧ h % 2 = row i j
  planeMask : ∀ i : Fin 5, i.val < 3 → ∃ p, L.IsPart w p ∧ InSpan a (ofInt p) ∧
    ∀ j : Fin 23, j.val < 7 →
      ∃ h : Int, 2 * L.dotQ (ofInt p) (a j) = (h : Rat) ∧ h % 2 = row i j

end FJ.Lattices.LongShadows.IntLattice.Model
