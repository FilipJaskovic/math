import ComparatorChallenges.PartitionPrinciple.Calculus

/-! The two ZF schemas, cardinal sums, the product principle and choice. -/
namespace ChoiceProofs.Logic
open Formula
variable {n : Nat}

def v0 : Fin (n+1) := 0
def v1 : Fin (n+2) := v0.succ
def v2 : Fin (n+3) := v1.succ
def v3 : Fin (n+4) := v2.succ
def v4 : Fin (n+5) := v3.succ
def up2 (i : Fin n) := i.succ.succ
def up3 (i : Fin n) := i.succ.succ.succ
def up4 (i : Fin n) := i.succ.succ.succ.succ

/- Ordered pairs and maps in the pure membership language. -/

def pairSet (z x y : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff ((eq v0 x.succ).or (eq v0 y.succ)))

def kuratowski (z x y : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff
    ((pairSet v0 x.succ x.succ).or (pairSet v0 x.succ y.succ)))

def entry (f x y : Fin n) : Formula n :=
  .ex ((mem v0 f.succ).and (kuratowski v0 x.succ y.succ))

def functionGraph (f A B : Fin n) : Formula n :=
  .and (.all ((mem v0 f.succ).imp
    (.ex (.ex ((mem v1 (up3 A)).and
      ((mem v0 (up3 B)).and (kuratowski v2 v1 v0)))))))
    (.and (.all ((mem v0 A.succ).imp (.ex (entry (up2 f) v1 v0))))
      (.all (.all (.all ((entry (up3 f) v2 v1).imp
        ((entry (up3 f) v2 v0).imp (eq v1 v0)))))))

def oneToOne (f : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v0).imp
    ((entry (up3 f) v1 v0).imp (eq v2 v1)))))

def surjective (f B : Fin n) : Formula n :=
  .all ((mem v0 B.succ).imp (.ex (entry (up2 f) v0 v1)))

def sameSize (A B : Fin n) : Formula n :=
  .ex ((functionGraph v0 A.succ B.succ).and
    ((oneToOne v0).and (surjective v0 B.succ)))

/- The two ZF schemas range over every formula with the indicated
number of free variables. The outer n parameters are universally closed. -/

def extensionality : Sentence :=
  .all (.all ((Formula.all ((mem v0 v2).iff (mem v0 v1))).imp (eq v1 v0)))

def empty : Sentence := .ex (.all (mem v0 v1).neg)

def pairing : Sentence := .all (.all (.ex (pairSet v0 v2 v1)))

def union : Sentence :=
  .all (.ex (.all ((mem v0 v1).iff (.ex ((mem v0 v3).and (mem v1 v0))))))

def power : Sentence :=
  .all (.ex (.all ((mem v0 v1).iff (.all ((mem v0 v1).imp (mem v0 v3))))))

def infinity : Sentence :=
  .ex (.and (.ex ((mem v0 v1).and (.all (mem v0 v1).neg)))
    (.all ((mem v0 v1).imp (.ex ((mem v0 v2).and
      (.all ((mem v0 v1).iff ((mem v0 v2).or (eq v0 v2)))))))))

def foundation : Sentence :=
  .all ((Formula.ex (mem v0 v1)).imp
    (.ex ((mem v0 v1).and (.all ((mem v0 v1).imp (mem v0 v2).neg)))))

def sepInstance (p : Formula (n+1)) : Sentence :=
  close (n:=n) (.all (.ex (.all ((mem v0 v1).iff ((mem v0 v2).and
    (rename (Fin.cases v0 up3) p))))))

def applied (p : Formula (n+2)) (x y : Fin (n+4)) : Formula (n+4) :=
  rename (Fin.cases y (Fin.cases x up4)) p

def singleValued (p : Formula (n+2)) : Formula (n+1) :=
  .all ((mem v0 v1).imp (.all (.all ((applied p v2 v1).imp
    ((applied p v2 v0).imp (eq v1 v0))))))

def repInstance (p : Formula (n+2)) : Sentence :=
  close (n:=n) (.all ((singleValued p).imp
    (.ex (.all ((mem v0 v1).iff (.ex ((mem v0 v3).and (applied p v0 v1))))))))

inductive Axiom : Sentence → Prop where
  | ext : Axiom extensionality
  | zero : Axiom empty
  | pair : Axiom pairing
  | union : Axiom union
  | power : Axiom power
  | infinity : Axiom infinity
  | foundation : Axiom foundation
  | separation {n : Nat} (p : Formula (n+1)) : Axiom (sepInstance p)
  | replacement {n : Nat} (p : Formula (n+2)) : Axiom (repInstance p)

/- The two sum principles, partition reversal and choice. -/

def partitionPrinciple : Sentence :=
  .all (.all ((Formula.ex ((functionGraph v0 v2 v1).and (surjective v0 v1))).imp
    (.ex ((functionGraph v0 v1 v2).and (oneToOne v0)))))

def taggedSum (I f X : Fin n) : Formula n :=
  .all ((mem v0 X.succ).iff (.ex (.ex (.ex ((mem v2 (up4 I)).and
    ((entry (up4 f) v2 v1).and ((mem v0 v1).and (kuratowski v3 v2 v0))))))))

def matching (I f g : Fin n) : Formula n :=
  .all (.all (.all ((mem v2 (up3 I)).imp ((entry (up3 f) v2 v1).imp
    ((entry (up3 g) v2 v0).imp (sameSize v1 v0))))))

def family (I f : Fin n) : Formula n := .ex (functionGraph f.succ I.succ v0)

def comparison (I f g X Y : Fin n) : Formula n :=
  (family I f).imp ((family I g).imp ((matching I f g).imp
    ((taggedSum I f X).imp ((taggedSum I g Y).imp (sameSize X Y)))))

def uniqueSums : Sentence :=
  .all (.all (.all (.all (.all (comparison v4 v3 v2 v1 v0)))))

def rectangle (I A P : Fin n) : Formula n :=
  .all ((mem v0 P.succ).iff (.ex (.ex ((mem v1 (up3 I)).and
    ((mem v0 (up3 A)).and (kuratowski v2 v1 v0))))))

def constantSize (I f A : Fin n) : Formula n :=
  .all (.all ((mem v1 (up2 I)).imp ((entry (up2 f) v1 v0).imp (sameSize v0 (up2 A)))))

def products : Sentence :=
  .all (.all (.all (.all (.all ((family v4 v3).imp ((constantSize v4 v3 v2).imp
    ((taggedSum v4 v3 v1).imp ((rectangle v4 v2 v0).imp (sameSize v1 v0)))))))))

def choice : Sentence :=
  .all ((Formula.all ((mem v0 v1).imp (.ex (mem v0 v1)))).imp
    (.ex (.ex ((functionGraph v1 v2 v0).and
      (.all (.all ((entry v3 v1 v0).imp (mem v0 v1))))))))

def withPP (s : Sentence) := Axiom s ∨ s = partitionPrinciple
def separated (s : Sentence) := withPP s ∨ s = uniqueSums.neg
def withSums (s : Sentence) := Axiom s ∨ s = uniqueSums
def withoutChoice (s : Sentence) := withSums s ∨ s = choice.neg
def withProducts (s : Sentence) := Axiom s ∨ s = products

end ChoiceProofs.Logic
