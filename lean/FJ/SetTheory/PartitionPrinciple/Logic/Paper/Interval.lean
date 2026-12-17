import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Grouping

/-! The initial element, the exact interval, the ordered list of the other
terms and the uniqueness criterion in Theorem 15.4. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def allowed (N W M c : Fin n) : Formula n :=
  .and (wellord N) (.and (smaller W N) (.and (smaller N M) (.neg (smaller N c))))

theorem sat_allowed (N W M c : Fin n) : Sat (allowed N W M c) v ↔
    WO (v N) ∧ v W ≼ v N ∧ v N ≼ v M ∧ ¬v N ≼ v c := by
  simp only [allowed,sat_and,sat_wellord,sat_smaller,sat_neg]

def term (X C N B : Fin n) : Formula n :=
  .ex (.and (appendCopies v0 C.succ N.succ B.succ) (sameSize X.succ v0))

def listed (X C B W M c : Fin n) : Formula n :=
  .or (sameSize X C) (.ex (.and (allowed v0 W.succ M.succ c.succ)
    (term X.succ C.succ v0 B.succ)))

def inInterval (X C B M : Fin n) : Formula n :=
  .and (smaller C X) (.ex (.and (appendCopies v0 C.succ M.succ B.succ) (smaller X.succ v0)))

def termOrder (N T C B : Fin n) : Formula n :=
  .ex (.and (appendCopies v0 C.succ N.succ B.succ)
    (.ex (.and (appendCopies v0 (up2 C) (up2 T) (up2 B))
      (.and ((smaller v1 v0).iff (smaller (up2 N) (up2 T))) (.neg (smaller v1 (up2 C)))))))

def orderedTerms (C B W M c : Fin n) : Formula n :=
  .all (.all ((allowed v1 (up2 W) (up2 M) (up2 c)).imp
    ((allowed v0 (up2 W) (up2 M) (up2 c)).imp
      (termOrder v1 v0 (up2 C) (up2 B)))))

def onlyOne (I F : Fin n) : Formula n :=
  .all (.all ((realizes (up2 I) (up2 F) v1).imp
    ((realizes (up2 I) (up2 F) v0).imp (sameSize v1 v0))))

variable [Base V]

theorem sat_listed (X C B W M c : Fin n) : Sat (listed X C B W M c) v ↔
    v X ≈ₛ v C ∨ ∃ N, WO N ∧ v W ≼ N ∧ N ≼ v M ∧ ¬N ≼ v c ∧
      v X ≈ₛ v C ⊕ₛ N ⊗ v B := by
  simp only [listed,term,sat_or,sat_same,sat_ex,sat_and,sat_allowed,sat_append,
    v0,entryAt,zeroAt,exists_eq_left,and_assoc]

theorem sat_interval (X C B M : Fin n) : Sat (inInterval X C B M) v ↔
    v C ≼ v X ∧ v X ≼ v C ⊕ₛ v M ⊗ v B := by
  simp only [inInterval,sat_and,sat_smaller,sat_ex,sat_append,v0,entryAt,zeroAt,exists_eq_left]

theorem sat_orderedTerms (C B W M c : Fin n) : Sat (orderedTerms C B W M c) v ↔
    ∀ N T, WO N → v W ≼ N → N ≼ v M → ¬N ≼ v c → WO T → v W ≼ T →
      T ≼ v M → ¬T ≼ v c →
        (v C ⊕ₛ N ⊗ v B ≼ v C ⊕ₛ T ⊗ v B ↔ N ≼ T) ∧ ¬v C ⊕ₛ N ⊗ v B ≼ v C := by
  simp only [orderedTerms,termOrder,sat_all,sat_imp,sat_allowed,sat_ex,sat_and,
    sat_append,sat_iff,sat_smaller,sat_neg,v1,v0,up2,entryAt,zeroAt,exists_eq_left,
    and_imp]

theorem sat_onlyOne (I F : Fin n) (h : Material.indexed (v I) (v F)) :
    Sat (onlyOne I F) v ↔
    ∀ X Y, Realizes (v I) (ev (v F)) X → Realizes (v I) (ev (v F)) Y → X ≈ₛ Y := by
  simp only [onlyOne,sat_all,sat_imp,sat_same,v1,v0,up2,entryAt,zeroAt]
  apply forall_congr'
  intro X
  apply forall_congr'
  intro Y
  exact imp_congr (sat_realizes _ _ _ h) (imp_congr (sat_realizes _ _ _ h) Iff.rfl)

end ChoiceProofs.Logic.Paper
