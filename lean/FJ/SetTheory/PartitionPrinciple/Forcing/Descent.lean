import FJ.SetTheory.PartitionPrinciple.Forcing.Locality

/-! Support descent for names for subsets. Starting from an equality
forced by one common extension, first prove agreement of all overlapping
translated triggers. Then build a new supported name by regularization.
No generic filter is needed in this argument. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {P I G : Type 1} [Order P] [Group G] [Action G I] [Action G P] [OrderedAction G P]

namespace Space

variable (S : Space P I G) {p r s t x y : P} {a b c : G} {A B : Code P I}

/-- Retain two subplacements with the specified relabellings, using
fresh indices for all other positions. -/
theorem placePair (sr : S.Separated p s r) (st : s ≤ t) (rt : r ≤ t)
    (ka : S.Fix p a) (kb : S.Fix p b) (apart : S.Separated p (a • s) (b • r))
    (x y : P) : ∃ h : G, (∀ i, S.has s i → h • i = a • i) ∧
        (∀ i, S.has r i → h • i = b • i) ∧
        ∀ i, S.has (h • t) i → (S.has x i ∨ S.has y i) →
          S.has (a • s) i ∨ S.has (b • r) i := by
  obtain ⟨g,fs,fr⟩ := S.patch ka kb sr apart
  let U := fun i => S.has (a • s) i ∨ S.has (b • r) i
  have u : ∀ i, U i → S.has (g • t) i := by
    rintro i (h|h)
    · rw [← S.moveBy fs] at h
      exact S.mono (OrderedAction.mono g st) h
    · rw [← S.moveBy fr] at h
      exact S.mono (OrderedAction.mono g rt) h
  obtain ⟨d,k,e⟩ := S.spare (g • t) x y (a • s) (b • r) u
  refine ⟨d*g,?_,?_,by rw [Action.compose]; exact e⟩
  · intro i v
    rw [Action.compose,fs _ v]
    exact k _ (.inl ((S.moved a s i).mpr v))
  · intro i v
    rw [Action.compose,fr _ v]
    exact k _ (.inr ((S.moved b r i).mpr v))

/-- The hypotheses at a single witness for equality. -/
structure Span (p s r t : P) (A B : Code P I) : Prop where
  ps : S.face p s
  pr : S.face p r
  sr : S.Separated p s r
  st : S.face s t
  rt : S.face r t
  left : S.Supports s A
  right : S.Supports r B
  witness : Equates t A B

theorem translated (k : S.Span p s r t A B) (ka : S.Fix p a)
    (kc : S.Fix p c) (apart : S.Separated p (a • s) (c • r)) (x y : P) :
    ∃ w, S.face (a • s) w ∧ S.face (c • r) w ∧
      Equates w (send a A) (send c B) ∧
      ∀ i, S.has w i → (S.has x i ∨ S.has y i) →
        S.has (a • s) i ∨ S.has (c • r) i := by
  obtain ⟨h,e,f,g⟩ := S.placePair k.sr (S.face_le k.st) (S.face_le k.rt) ka kc apart x y
  refine ⟨h • t,?_,?_,?_,g⟩
  · rw [← S.moveBy e]; exact S.face_move k.st _
  · rw [← S.moveBy f]; exact S.face_move k.rt _
  · rw [← S.moveCode k.left e,← S.moveCode k.right f]
    exact k.witness.move _

theorem atDisjoint (k : S.Span p s r t A B) (ka : S.Fix p a) (kb : S.Fix p b)
    (apart : S.Separated p (a • s) (b • s)) (ax : a • s ≤ x) (bx : b • s ≤ x) :
    ∃ w, x ≤ w ∧ Equates w (send a A) (send b A) := by
  have pa : p ≤ a • s := by
    have e := OrderedAction.mono a (S.face_le k.ps)
    rwa [S.rigidity _ _ ka] at e
  have pb : p ≤ b • s := by
    have e := OrderedAction.mono b (S.face_le k.ps)
    rwa [S.rigidity _ _ kb] at e
  obtain ⟨c,kc,ec⟩ := S.fresh (S.face_le k.pr) x
  have pc : p ≤ c • r := by
    have e := OrderedAction.mono c (S.face_le k.pr)
    rwa [S.rigidity _ _ kc] at e
  obtain ⟨y,ay,cy,dy,sy⟩ := S.translated k ka kc (ec.symm.shrink ax Order.rfl) x x
  obtain ⟨z,bz,cz,dz,sz⟩ := S.translated k kb kc (ec.symm.shrink bx Order.rfl) x y
  have ua : S.Separated (a • s) y x := by
    intro i yi xi
    exact (sy i yi (.inl xi)).elim id (fun j => S.mono pa (ec i j xi))
  have ub : S.Separated (b • s) z x := by
    intro i zi xi
    exact (sz i zi (.inl xi)).elim id (fun j => S.mono pb (ec i j xi))
  have uc : S.Separated (c • r) y z := by
    intro i yi zi
    rcases sz i zi (.inr yi) with j | j
    · exact S.mono pc (apart i (ua i yi (S.mono bx j)) j)
    · exact j
  obtain ⟨w,xw,yw,zw⟩ := S.three ay ax ua bz bx ub cy (S.face_le cz) uc
  exact ⟨w,xw,(dy.up yw).chain (dz.up zw).symm⟩

theorem atDisjointAll (k : S.Span p s r t A B) (ka : S.Fix p a) (kb : S.Fix p b)
    (apart : S.Separated p (a • s) (b • s)) (ax : a • s ≤ x) (bx : b • s ≤ x) :
    Equates x (send a A) (send b A) :=
  Equates.dense (fun _ xw => S.atDisjoint k ka kb apart (trans ax xw) (trans bx xw))

theorem anyOverlap (k : S.Span p s r t A B) (ka : S.Fix p a) (kb : S.Fix p b)
    (ax : a • s ≤ x) (bx : b • s ≤ x) : Equates x (send a A) (send b A) := by
  apply Equates.dense
  intro y xy
  have pa := OrderedAction.mono a (S.face_le k.ps)
  rw [S.rigidity _ _ ka] at pa
  obtain ⟨c,w,kc,sep,yw,cw⟩ := S.copy k.ps (trans pa (trans ax xy))
  have eqA := S.atDisjointAll k ka kc (sep.symm.shrink (trans ax xy) Order.rfl)
    (trans ax (trans xy yw)) cw
  have eqB := S.atDisjointAll k kb kc (sep.symm.shrink (trans bx xy) Order.rfl)
    (trans bx (trans xy yw)) cw
  exact ⟨w,yw,eqA.chain eqB.symm⟩

def hit (p s : P) (A : Code P I) (i : I) (q : P) :=
  ∃ g : G, S.Fix p g ∧ g • s ≤ q ∧ (send g A i).holds q

def mix (p s : P) (A : Code P I) : Code P I :=
  fun i => Value.close (S.hit p s A i)

theorem hitMove (ka : S.Fix p a) {i : I} (h : S.hit p s A i x) :
    S.hit p s A (a • i) (a • x) := by
  obtain ⟨g,kg,gx,m⟩ := h
  refine ⟨a*g,ka.mul kg,?_,?_⟩
  · rw [Action.compose]
    exact OrderedAction.mono a gx
  · rw [sendMul]
    exact (sent a _ _ _).mpr m

theorem mixSupported (p s : P) (A : Code P I) : S.Supports p (S.mix p s A) := by
  intro g kg
  apply funext
  intro i
  apply Value.ext
  intro q
  change DenseHere (Inv.inv g • q) (S.hit p s A (Inv.inv g • i)) ↔ DenseHere q (S.hit p s A i)
  rw [DenseHere.move]
  have e : ∀ x, S.hit p s A (Inv.inv g • i) (Inv.inv g • x) ↔ S.hit p s A i x := by
    intro x
    refine ⟨fun h => ?_, S.hitMove kg.inv⟩
    simpa only [undoAct] using S.hitMove kg h
  simp only [e]

theorem mixHere (k : S.Span p s r t A B) : Equates s A (S.mix p s A) := by
  intro q sq i
  constructor
  · intro u
    apply Value.close_intro
    intro y qy
    refine ⟨1,Sites.Fix.id S.toSites p,?_,?_⟩
    · rw [Action.ident]; exact trans sq qy
    · rw [sendIdent]; exact (A i).stronger qy u
  · intro d
    apply (A i).regular
    intro y qy
    obtain ⟨z,yz,g,kg,gz,v⟩ := d y qy
    have e := S.anyOverlap k kg (Sites.Fix.id S.toSites p) gz
      (by rw [Action.ident]; exact trans sq (trans qy yz))
    rw [sendIdent] at e
    exact ⟨z,yz,(e _ Order.rfl i).mp v⟩

theorem supportsUp (h : S.Supports p A) (ps : p ≤ s) : S.Supports s A :=
  fun g kg => h g (kg.under ps)

theorem supportsCut (h : S.Supports (S.cut t p) A) (pt : p ≤ t) : S.Supports p A :=
  fun g kg => h g (fun i v => kg i (S.cut_sites pt i v))

/-- Use empty Cohen parts at p,s,r and an arbitrary Cohen part at t.
The resulting subset is supported on the intersection, and already agrees
with each original at the restriction of that one witness. -/
theorem descend (ps : p ≤ s) (pr : p ≤ r) (sr : S.Separated p s r)
    (st : s ≤ t) (rt : r ≤ t) (a : S.Supports s A) (b : S.Supports r B)
    (e : Equates t A B) :
    let C := S.mix (S.cut t p) (S.cut t s) A
    S.Supports p C ∧ Equates (S.cut t s) A C ∧ Equates (S.cut t r) B C := by
  have pt := trans ps st
  have k : S.Span (S.cut t p) (S.cut t s) (S.cut t r) t A B :=
    ⟨S.cut_chain ps st,S.cut_chain pr rt,
      fun i u v => S.mono (S.cut_base pt) (sr i (S.cut_sites st i u) (S.cut_sites rt i v)),
      S.cut_face st,S.cut_face rt,S.supportsUp a (S.cut_base st),
      S.supportsUp b (S.cut_base rt),e⟩
  have h := S.supportsCut (S.mixSupported _ (S.cut t s) A) pt
  have f := S.mixHere k
  exact ⟨h,f,S.decide rt (S.equalSupported b (S.supportsUp h pr))
    (e.symm.chain (f.up (S.face_le k.st)))⟩

end Space
end DiagramForcing

#print axioms DiagramForcing.Space.anyOverlap
#print axioms DiagramForcing.Space.mixSupported
#print axioms DiagramForcing.Space.descend
