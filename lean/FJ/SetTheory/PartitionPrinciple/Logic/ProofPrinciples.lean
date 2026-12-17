import FJ.SetTheory.PartitionPrinciple.Logic.ProofSyntax

/-! The PP and FB sentences in the language with just membership and
equality. Each abbreviation has a truth lemma in every structure on ℕ.
The graph must have the specified domain and land in the given codomain. -/
namespace ChoiceProofs.Logic
open Formula
variable {E : Relation} {n : Nat} {v : Fin n → Nat}

-- The last bound variable has index zero.
def v0 : Fin (n+1) := 0
def v1 : Fin (n+2) := v0.succ
def v2 : Fin (n+3) := v1.succ
def v3 : Fin (n+4) := v2.succ
def v4 : Fin (n+5) := v3.succ
def up2 (i : Fin n) := i.succ.succ
def up3 (i : Fin n) := i.succ.succ.succ
def up4 (i : Fin n) := i.succ.succ.succ.succ

def pairSet (z x y : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff ((eq v0 x.succ).or (eq v0 y.succ)))

theorem holds_pairSet (z x y : Fin n) :
    holds E (pairSet z x y) v ↔ unordered E (v z) (v x) (v y) := by
  simp only [holds, holds_iff, holds_all, holds_or, first, extended, v0, pairSet, unordered]

def kuratowski (z x y : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff
    ((pairSet v0 x.succ x.succ).or (pairSet v0 x.succ y.succ)))

theorem holds_kuratowski (z x y : Fin n) :
    holds E (kuratowski z x y) v ↔ ordered E (v z) (v x) (v y) := by
  simp only [holds, holds_iff, holds_all, holds_or, first, extended, v0, kuratowski,
    holds_pairSet, ordered]

def entry (f x y : Fin n) : Formula n :=
  .ex ((mem v0 f.succ).and (kuratowski v0 x.succ y.succ))

theorem holds_entry (f x y : Fin n) :
    holds E (entry f x y) v ↔ edge E (v f) (v x) (v y) := by
  simp only [holds, first, extended, v0, entry, holds_kuratowski, edge]

def functionGraph (f A B : Fin n) : Formula n :=
  .and (.all ((mem v0 f.succ).imp
    (.ex (.ex ((mem v1 (up3 A)).and
      ((mem v0 (up3 B)).and (kuratowski v2 v1 v0)))))))
    (.and (.all ((mem v0 A.succ).imp (.ex (entry (up2 f) v1 v0))))
      (.all (.all (.all ((entry (up3 f) v2 v1).imp
        ((entry (up3 f) v2 v0).imp (eq v1 v0)))))))

theorem holds_functionGraph (f A B : Fin n) :
    holds E (functionGraph f A B) v ↔ maps E (v f) (v A) (v B) := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, up2, up3,
    functionGraph, holds_kuratowski, holds_entry, maps]

def oneToOne (f : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v0).imp
    ((entry (up3 f) v1 v0).imp (eq v2 v1)))))

theorem holds_oneToOne (f : Fin n) :
    holds E (oneToOne f) v ↔ injective E (v f) := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, up3, oneToOne,
    holds_entry, injective]

def surjective (f B : Fin n) : Formula n :=
  .all ((mem v0 B.succ).imp (.ex (entry (up2 f) v0 v1)))

theorem holds_surjective (f B : Fin n) :
    holds E (surjective f B) v ↔ onto E (v f) (v B) := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, up2, surjective,
    holds_entry, onto]

def sameSize (A B : Fin n) : Formula n :=
  .ex ((functionGraph v0 A.succ B.succ).and
    ((oneToOne v0).and (surjective v0 B.succ)))

theorem holds_sameSize (A B : Fin n) :
    holds E (sameSize A B) v ↔ equinumerous E (v A) (v B) := by
  simp only [holds, first, extended, v0, sameSize, holds_functionGraph, holds_oneToOne,
    holds_surjective, equinumerous]

def partitionPrinciple : Sentence :=
  .all (.all ((Formula.ex ((functionGraph v0 v2 v1).and (surjective v0 v1))).imp
    (.ex ((functionGraph v0 v1 v2).and (oneToOne v0)))))

theorem pp_truth : trueIn E partitionPrinciple ↔ PP E := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, trueIn,
    partitionPrinciple, holds_functionGraph, holds_surjective, holds_oneToOne, PP]

def taggedSum (I f X : Fin n) : Formula n :=
  .all ((mem v0 X.succ).iff (.ex (.ex (.ex ((mem v2 (up4 I)).and
    ((entry (up4 f) v2 v1).and ((mem v0 v1).and (kuratowski v3 v2 v0))))))))

theorem holds_taggedSum (I f X : Fin n) :
    holds E (taggedSum I f X) v ↔ sum E (v I) (v f) (v X) := by
  simp only [holds, holds_iff, holds_all, first, extended, v0, v1, v2, v3, up4, taggedSum,
    holds_entry, holds_kuratowski, sum]

def matching (I f g : Fin n) : Formula n :=
  .all (.all (.all ((mem v2 (up3 I)).imp ((entry (up3 f) v2 v1).imp
    ((entry (up3 g) v2 v0).imp (sameSize v1 v0))))))

theorem holds_matching (I f g : Fin n) :
    holds E (matching I f g) v ↔ ∀ i A B, E i (v I) → edge E (v f) i A →
      edge E (v g) i B → equinumerous E A B := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, up3, matching,
    holds_entry, holds_sameSize]

def family (I f : Fin n) : Formula n := .ex (functionGraph f.succ I.succ v0)

def comparison (I f g X Y : Fin n) : Formula n :=
  (family I f).imp ((family I g).imp ((matching I f g).imp
    ((taggedSum I f X).imp ((taggedSum I g Y).imp (sameSize X Y)))))

def uniqueSums : Sentence :=
  .all (.all (.all (.all (.all (comparison v4 v3 v2 v1 v0)))))

theorem fb_truth : trueIn E uniqueSums ↔ FB E := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, v3, v4, trueIn,
    uniqueSums, comparison, family, holds_functionGraph, holds_matching, holds_taggedSum,
    holds_sameSize, FB]

end ChoiceProofs.Logic

