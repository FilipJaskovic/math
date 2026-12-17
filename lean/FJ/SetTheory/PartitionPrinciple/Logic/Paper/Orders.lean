import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Sets
import FJ.SetTheory.PartitionPrinciple.Cardinals.FirstUncountable
import FJ.SetTheory.PartitionPrinciple.Cardinals.Successor

/-! First-order descriptions of the wellorders and the two distinguished ordinals.
For ω use the least inductive set, so even the numeral predicate quantifies
only over elements of the structure. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def inhabited (x : Fin n) : Formula n := .ex (mem v0 x.succ)

omit [Sets V] [Pairing V] in
theorem sat_inhabited (x : Fin n) : Sat (inhabited x) v ↔ ∃ y, y ∈ v x := by
  simp only [inhabited,sat_ex,sat_mem,v0,zeroAt,entryAt]

def orderedBy (a l : Fin n) : Formula n :=
  .and (.all (.all ((mem v1 (up2 a)).imp ((mem v0 (up2 a)).imp
    ((entry (up2 l) v1 v0).imp ((entry (up2 l) v0 v1).imp (eq v1 v0)))))))
    (.all ((subset v0 a.succ).imp ((inhabited v0).imp
      (.ex ((mem v0 v1).and (.all ((mem v0 v2).imp (entry (up3 l) v1 v0))))))))

theorem sat_orderedBy (a l : Fin n) : Sat (orderedBy a l) v ↔ Material.OrderOn (v a) (v l) := by
  simp only [orderedBy,sat_and,sat_all,sat_imp,sat_mem,sat_entry,sat_eq,sat_subset,
    sat_inhabited,sat_ex,v2,v1,v0,up3,up2,zeroAt,entryAt]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.antisymm,h.least⟩⟩

def wellord (a : Fin n) : Formula n := .ex (orderedBy a.succ v0)

theorem sat_wellord (a : Fin n) : Sat (wellord a) v ↔ WO (v a) := by
  simp only [wellord,sat_ex,sat_orderedBy,v0,zeroAt,entryAt,WO]

def transitive (a : Fin n) : Formula n := .all ((mem v0 a.succ).imp (subset v0 a.succ))

omit [Sets V] [Pairing V] in
theorem sat_transitive (a : Fin n) : Sat (transitive a) v ↔ TransitiveSet (v a) := by
  simp only [transitive,sat_all,sat_imp,sat_mem,sat_subset,v0,zeroAt,entryAt,TransitiveSet]

def nextCardinal (a b : Fin n) : Formula n :=
  .and (transitive b)
    (.and (.all ((mem v0 b.succ).imp (transitive v0)))
    (.and (.all ((mem v0 b.succ).imp (smaller v0 a.succ)))
    (.and (.neg (smaller b a)) (.and (wellord b)
      (.all ((wellord v0).imp ((smaller b.succ v0).neg.imp (smaller v0 a.succ))))))))

theorem sat_nextCardinal (a b : Fin n) :
    Sat (nextCardinal a b) v ↔ NextOrdinal (v a) (v b) := by
  simp only [nextCardinal,sat_transitive,sat_all,sat_and,sat_imp,sat_neg,sat_mem,
    sat_smaller,sat_wellord,v0,zeroAt,entryAt]
  exact ⟨fun ⟨m,f,h,w,z,k⟩ => ⟨m,f,h,w,z,k⟩,
    fun h => ⟨h.transitive,h.ordinals,h.short,h.long,h.order,h.bound⟩⟩

def step (x y : Fin n) : Formula n :=
  .all ((mem v0 y.succ).iff ((mem v0 x.succ).or (eq v0 x.succ)))

def inductiveSet (a : Fin n) : Formula n :=
  .and (.ex ((emptySet v0).and (mem v0 a.succ)))
    (.all ((mem v0 a.succ).imp (.ex ((mem v0 (up2 a)).and (step v1 v0)))))

def naturals (o : Fin n) : Formula n :=
  .and (inductiveSet o) (.all ((inductiveSet v0).imp (subset o.succ v0)))

variable [Base V]
def InductiveSet (a : V) := nil ∈ a ∧
  ∀ x, x ∈ a → ∃ y, y ∈ a ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x

omit [Pairing V] in
theorem sat_inductive (a : Fin n) : Sat (inductiveSet a) v ↔ InductiveSet (v a) := by
  simp only [inductiveSet,step,InductiveSet,sat_and,sat_ex,sat_empty,sat_mem,sat_imp,
    sat_all,sat_iff,sat_or,sat_eq,v1,v0,up2,zeroAt,entryAt,exists_eq_left]

omit [Pairing V] in
theorem sat_naturals {o : Fin n} (h : Omega (v o)) : Sat (naturals o) v := by
  simp only [naturals,sat_and,sat_all,sat_inductive,sat_imp,sat_subset,v0,zeroAt,entryAt]
  obtain ⟨N,_,r,d⟩ := h
  have z : N 0 = nil := Sets.ext fun x => by simp [d]
  have s (k : Nat) (x : V) : x ∈ N (k+1) ↔ x ∈ N k ∨ x = N k := by
    rw [d,d]
    constructor
    · rintro ⟨i,t,e⟩
      exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t)).elim (fun l => .inl ⟨i,l,e⟩)
        (fun j => .inr (e.trans (congrArg N j)))
    rintro (⟨j,b,e⟩|e)
    · exact ⟨_,Nat.lt_succ_of_lt b,e⟩
    exact ⟨_,Nat.lt_succ_self k,e⟩
  constructor
  · refine ⟨(r _).mpr ⟨0,z.symm⟩,?_⟩
    intro x t
    obtain ⟨k,rfl⟩ := (r x).mp t
    exact ⟨_,(r _).mpr ⟨k+1,rfl⟩,s k⟩
  intro a w x t
  obtain ⟨k,rfl⟩ := (r x).mp t
  clear t
  induction k with
  | zero => exact z.symm ▸ w.1
  | succ k ih =>
    obtain ⟨y,u,b⟩ := w.2 _ ih
    have e : y = N (k+1) := Sets.ext fun i => (b i).trans (s k i).symm
    exact e ▸ u

end ChoiceProofs.Logic.Paper
