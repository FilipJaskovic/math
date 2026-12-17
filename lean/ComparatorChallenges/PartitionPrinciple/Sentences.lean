import ComparatorChallenges.PartitionPrinciple.Theory

/-! The joint first-order sentence for Theorems A and B.
All additional predicates below are abbreviations for formulas.
For each binder, v0 is the newest variable and upN shifts an earlier
variable past N binders. The final existential block shares o, K, W, B, H. -/
namespace ChoiceProofs.Logic.Paper
open Formula
variable {n : Nat}

def v5 : Fin (n+6) := v4.succ
def up5 (i : Fin n) := (up4 i).succ
def up6 (i : Fin n) := (up5 i).succ

/- Sets, cardinal comparisons and wellorders. -/

def subset (x y : Fin n) : Formula n := .all ((mem v0 x.succ).imp (mem v0 y.succ))

def smaller (A B : Fin n) : Formula n :=
  .ex ((functionGraph v0 A.succ B.succ).and (oneToOne v0))

def cartesian (z a b : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff (.ex (.ex ((mem v1 (up3 a)).and
    ((mem v0 (up3 b)).and (kuratowski v2 v1 v0))))))

def powerset (z a : Fin n) : Formula n := .all ((mem v0 z.succ).iff (subset v0 a.succ))

def copiesIn (a b x : Fin n) : Formula n :=
  .ex ((cartesian v0 a.succ b.succ).and (smaller v0 x.succ))

def withinProduct (x a b : Fin n) : Formula n :=
  .ex ((cartesian v0 a.succ b.succ).and (smaller x.succ v0))

def space (z a b : Fin n) : Formula n :=
  .all ((mem v0 z.succ).iff (functionGraph v0 a.succ b.succ))

def exponent (i a b : Fin n) : Formula n :=
  .ex ((space v0 i.succ a.succ).and (sameSize v0 b.succ))

def emptySet (a : Fin n) : Formula n := .all (.neg (mem v0 a.succ))

def disjoint (z a b : Fin n) : Formula n :=
  .ex ((emptySet v0).and (.ex ((pairSet v0 v1 v1).and
    (.all ((mem v0 (up3 z)).iff
      ((.ex ((mem v0 (up4 a)).and (kuratowski v1 v3 v0)) : Formula _).or
       (.ex ((mem v0 (up4 b)).and (kuratowski v1 v2 v0)))))))))

def inhabited (x : Fin n) : Formula n := .ex (mem v0 x.succ)

def orderedBy (a l : Fin n) : Formula n :=
  .and (.all (.all ((mem v1 (up2 a)).imp ((mem v0 (up2 a)).imp
    ((entry (up2 l) v1 v0).imp ((entry (up2 l) v0 v1).imp (eq v1 v0)))))))
    (.all ((subset v0 a.succ).imp ((inhabited v0).imp
      (.ex ((mem v0 v1).and (.all ((mem v0 v2).imp (entry (up3 l) v1 v0))))))))

def wellord (a : Fin n) : Formula n := .ex (orderedBy a.succ v0)

def transitive (a : Fin n) : Formula n := .all ((mem v0 a.succ).imp (subset v0 a.succ))

def nextCardinal (a b : Fin n) : Formula n :=
  .and (transitive b)
    (.and (.all ((mem v0 b.succ).imp (transitive v0)))
    (.and (.all ((mem v0 b.succ).imp (smaller v0 a.succ)))
    (.and (.neg (smaller b a)) (.and (wellord b)
      (.all ((wellord v0).imp ((smaller b.succ v0).neg.imp (smaller v0 a.succ))))))))

def step (x y : Fin n) : Formula n :=
  .all ((mem v0 y.succ).iff ((mem v0 x.succ).or (eq v0 x.succ)))

def inductiveSet (a : Fin n) : Formula n :=
  .and (.ex ((emptySet v0).and (mem v0 a.succ)))
    (.all ((mem v0 a.succ).imp (.ex ((mem v0 (up2 a)).and (step v1 v0)))))

def naturals (o : Fin n) : Formula n :=
  .and (inductiveSet o) (.all ((inductiveSet v0).imp (subset o.succ v0)))

/- The families of wellorderable summands in §14 have arbitrary index. -/

def allEqual (f g : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 g) v2 v0).imp (sameSize v1 v0)))))

def paired (X Y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex
    (.and (family v4 v3) (.and (family v4 v2) (.and (allEqual v3 v2)
      (.and (taggedSum v4 v3 v1) (.and (taggedSum v4 v2 v0)
        (.and (sameSize v1 (up5 X)) (sameSize v0 (up5 Y))))))))))))

def rowsOfSize (f H : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (sameSize v0 (up2 H))))

def realizes (I f X : Fin n) : Formula n :=
  .ex (.and (family I.succ v0) (.and (allEqual v0 f.succ)
    (.ex (.and (taggedSum (up2 I) v1 v0) (sameSize v0 (up2 X))))))

def orderedRows (f : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (wellord v0)))

def nonemptyRows (f : Fin n) : Formula n :=
  .all (.all ((entry (up2 f) v1 v0).imp (inhabited v0)))

def chooses (f c : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 c) v2 v0).imp (mem v0 v1)))))

def orders (f r : Fin n) : Formula n :=
  .all (.all (.all ((entry (up3 f) v2 v1).imp
    ((entry (up3 r) v2 v0).imp (.and (orderedBy v1 v0)
      (.ex ((cartesian v0 v2 v2).and (subset v1 v0))))))))

def choiceOnRows : Sentence :=
  .all (.all ((family v1 v0).imp ((orderedRows v0).imp
    (.and (.ex (.and (family v2 v0) (orders v1 v0)))
      ((nonemptyRows v0).imp (.ex (.and (family v2 v0) (chooses v1 v0))))))))

def equalOnRows : Sentence :=
  .all (.all (.all (.all (.all
    ((family v4 v3).imp ((family v4 v2).imp ((orderedRows v3).imp
      ((allEqual v3 v2).imp ((taggedSum v4 v3 v1).imp
        ((taggedSum v4 v2 v0).imp (sameSize v1 v0)))))))))))

/- Theorem A and the additional restrictions on the projection. -/

def fibre (r i U : Fin n) : Formula n :=
  .all ((mem v0 U.succ).iff (entry r.succ v0 i.succ))

def ontoWithFibres (B H : Fin n) : Formula n :=
  .ex (.and (functionGraph v0 B.succ H.succ)
    (.and (surjective v0 H.succ) (.all ((mem v0 (up2 H)).imp
      (.ex (.and (fibre v2 v1 v0) (sameSize v0 (up3 H))))))))

def partition (B H : Fin n) : Formula n :=
  .and (.ex (.and (cartesian v0 H.succ H.succ) (sameSize v0 H.succ)))
    (.and (ontoWithFibres B H) (.neg (withinProduct B H H)))

def gap (B H : Fin n) : Formula n :=
  .all ((wellord v0).imp (.neg (withinProduct B.succ v0 H.succ)))

def counterexample (o B H : Fin n) : Formula n :=
  .and (subset H B) (.and (exponent o H H) (.and (partition B H) (gap B H)))

def hasSection (B r R : Fin n) : Formula n :=
  .ex (.and (functionGraph v0 R.succ B.succ)
    (.all ((mem v0 (up2 R)).imp
      (.ex (.and (entry v2 v1 v0) (entry (up3 r) v0 v1))))))

def graphImage (r D Y : Fin n) : Formula n :=
  .all ((mem v0 Y.succ).iff (.ex (.and (mem v0 (up2 D)) (entry (up2 r) v0 v1))))

def smallImages (B H r : Fin n) : Formula n :=
  .all ((wellord v0).imp (.all ((subset v0 (up2 B)).imp
    ((withinProduct v0 v1 (up2 H)).imp
      (.ex (.and (graphImage (up3 r) v1 v0) (wellord v0)))))))

def sectionCriterion (B H r : Fin n) : Formula n :=
  .all ((subset v0 H.succ).imp ((hasSection B.succ r.succ v0).iff (wellord v0)))

def fullFibres (B H r : Fin n) : Formula n :=
  .and (functionGraph r B H) (.and (surjective r H) (.all ((mem v0 H.succ).imp
    (.ex (.and (fibre (up2 r) v1 v0) (.and (sameSize v0 (up2 H)) (.neg (wellord v0))))))))

def projection (B H : Fin n) : Formula n :=
  .and (.neg (wellord H)) (.ex (.and (fullFibres B.succ H.succ v0)
    (.and (smallImages B.succ H.succ v0) (sectionCriterion B.succ H.succ v0))))

/- Theorem B. The three coordinates are representatives of cardinalities.
The paired-sum criterion uses only the first two. -/

def width (x a : Fin n) : Formula n :=
  .and (wellord a) (.and (smaller a x)
    (.all ((wellord v0).imp ((smaller v0 x.succ).imp (smaller v0 a.succ)))))

def copies (x b a : Fin n) : Formula n :=
  .and (wellord a) (.and (copiesIn a b x)
    (.all ((wellord v0).imp ((copiesIn v0 b.succ x.succ).imp (smaller v0 a.succ)))))

def coordinates (B H X a b c : Fin n) : Formula n :=
  .and (width X a) (.and (copies X H b) (copies X B c))

def appendCopies (z a k b : Fin n) : Formula n :=
  .ex ((cartesian v0 k.succ b.succ).and (disjoint z.succ a.succ v0))

def decomposition (B H X a b c : Fin n) : Formula n :=
  .ex (.and (cartesian v0 b.succ H.succ)
    (.ex (.and (appendCopies v0 v1 (up2 c) (up2 B))
      (.ex (.and (disjoint v0 (up3 a) v1) (sameSize (up3 X) v0))))))

def profile (B H X a b c : Fin n) : Formula n :=
  (coordinates B H X a b c).and (decomposition B H X a b c)

def normalForms (B H : Fin n) : Formula n :=
  .all (.ex (.ex (.ex (profile (up4 B) (up4 H) v3 v2 v1 v0))))

def compareTwo (X a b c Y d e f : Fin n) : Formula n :=
  .and ((smaller X Y).iff (.and (smaller a d) (.and (smaller b e) (smaller c f))))
    ((paired X Y).iff (.and (sameSize a d) (sameSize b e)))

def compareFrom (B H X a b c : Fin n) : Formula n :=
  .all (.all (.all (.all
    ((profile (up4 B) (up4 H) v3 v2 v1 v0).imp
      (compareTwo (up4 X) (up4 a) (up4 b) (up4 c) v3 v2 v1 v0)))))

def classification (B H : Fin n) : Formula n :=
  .and (normalForms B H) (.all (.all (.all (.all
    ((profile (up4 B) (up4 H) v3 v2 v1 v0).imp
      (compareFrom (up4 B) (up4 H) v3 v2 v1 v0))))))

/- Increasing chains and the full interval for a prescribed family (§15). -/

def sameTerms (g J H : Fin n) : Formula n :=
  .all (.all ((entry (up2 g) v1 v0).imp
    (.and (family (up2 J) v0) (rowsOfSize v0 (up2 H)))))

def increasing (g J l : Fin n) : Formula n :=
  .all (.all (.all (.all (.all (.all
    ((entry (up6 g) v5 v3).imp ((entry (up6 g) v4 v2).imp
      ((entry (up6 l) v5 v4).neg.imp ((taggedSum (up6 J) v2 v1).imp
        ((taggedSum (up6 J) v3 v0).imp
          (.and (smaller v1 v0) (.neg (smaller v0 v1)))))))))))))

def chains (H : Fin n) : Formula n :=
  .all (.all ((orderedBy v1 v0).imp
    (.ex (.ex (.and (family v3 v0)
      (.and (sameTerms v0 v1 (up4 H)) (increasing v0 v1 v2)))))))

def labels (P F : Fin n) : Formula n :=
  .all (.all (.all (.all (.all (.all
    ((entry (up6 P) v5 v1).imp ((entry (up6 P) v4 v0).imp
      ((entry (up6 F) v5 v3).imp ((entry (up6 F) v4 v2).imp
        ((eq v1 v0).iff (sameSize v3 v2)))))))))))

def assigned (P F A : Fin n) : Formula n :=
  .all (.all (.all (.all
    ((entry (up4 P) v3 v2).imp ((entry (up4 F) v3 v1).imp
      ((entry (up4 A) v2 v0).imp (sameSize v1 v0)))))))

def multiplicity (y J a H : Fin n) : Formula n :=
  .ex (.ex (.and (copies (up2 J) (up2 H) v1)
    (.and (copies (up2 a) (up2 H) v0) (cartesian (up2 y) v1 v0))))

def block (P H t a x y : Fin n) : Formula n :=
  .ex (.and (fibre P.succ t.succ v0) (.and (cartesian x.succ v0 a.succ)
    (multiplicity y.succ v0 a.succ H.succ)))

def blocks (P H A R S : Fin n) : Formula n :=
  .all (.all (.all (.all ((entry (up4 A) v3 v2).imp
    ((entry (up4 R) v3 v1).imp ((entry (up4 S) v3 v0).imp
      (block (up4 P) (up4 H) v3 v2 v1 v0)))))))

def ontoLabels (P T : Fin n) : Formula n :=
  .and (surjective P T) (.all (.all ((entry (up2 P) v1 v0).imp (mem v0 (up2 T)))))

def endpoints (I F H C M : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (.ex
    (.and (wellord v4) (.and (family (up5 I) v3) (.and (ontoLabels v3 v4)
    (.and (family v4 v2) (.and (family v4 v1) (.and (family v4 v0)
    (.and (labels v3 (up5 F)) (.and (assigned v3 (up5 F) v2)
    (.and (blocks v3 (up5 H) v2 v1 v0)
      (.and (taggedSum v4 v1 (up5 C)) (taggedSum v4 v0 (up5 M))))))))))))))))

def allowed (N W M c : Fin n) : Formula n :=
  .and (wellord N) (.and (smaller W N) (.and (smaller N M) (.neg (smaller N c))))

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

def spectrum (I F B H W C M c : Fin n) : Formula n :=
  .and (wellord M) (.and (copiesIn M H C) (.and (copies C B c)
    (.and (.all (.and
      ((realizes I.succ F.succ v0).iff (inInterval v0 C.succ B.succ M.succ))
      ((realizes I.succ F.succ v0).iff (listed v0 C.succ B.succ W.succ M.succ c.succ))))
    (.and (orderedTerms C B W M c) ((onlyOne I F).iff (smaller M c))))))

def bounds (I F B H W : Fin n) : Formula n :=
  .ex (.ex (.ex (.and (endpoints (up3 I) (up3 F) (up3 H) v2 v1)
    (spectrum (up3 I) (up3 F) (up3 B) (up3 H) (up3 W) v2 v1 v0))))

def allAssignments (B H W : Fin n) : Formula n :=
  .all (.all ((family v1 v0).imp (bounds v1 v0 (up2 B) (up2 H) (up2 W))))

/- Exponentiation and the joint statements. Only the sharpened version
adds the assertion that W is the successor cardinal of K. -/

def rightMultiple (X T B : Fin n) : Formula n :=
  .ex ((cartesian v0 T.succ B.succ).and (sameSize X.succ v0))

def powerScale (K B H : Fin n) : Formula n :=
  .all ((wellord v0).imp ((smaller K.succ v0).imp
    (.ex ((powerset v0 v1).and (.ex (.and (width v1 v0)
      (.and (exponent v2 (up3 H) v1) (.and (exponent v2 (up3 B) v1)
        (rightMultiple v1 v0 (up3 B))))))))))

def assertions (o K W B H : Fin n) : Formula n :=
  .and (naturals o)
    (.and (nextCardinal o K)
    (.and (powerset B K)
    (.and (counterexample o B H)
    (.and (projection B H)
    (.and (width B W)
    (.and (width H W)
    (.and (classification B H)
    (.and (chains H)
    (.and (allAssignments B H W)
    (.and (exponent o B B) (powerScale K B H)))))))))))

def conclusions (o K W B H : Fin n) : Formula n :=
  .and (nextCardinal K W) (assertions o K W B H)

def mainStatement : Sentence := .ex (.ex (.ex (.ex (.ex (assertions v4 v3 v2 v1 v0)))))

def joint : Sentence := .ex (.ex (.ex (.ex (.ex (conclusions v4 v3 v2 v1 v0)))))

def withConclusions (r : Sentence) (s : Sentence) :=
  separated s ∨ s = products.neg ∨ s = choiceOnRows ∨ s = equalOnRows ∨ s = r

def mainTheory : Theory := withConclusions mainStatement

def theory : Theory := withConclusions joint

end ChoiceProofs.Logic.Paper
