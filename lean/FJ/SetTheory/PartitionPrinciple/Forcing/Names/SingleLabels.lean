import FJ.SetTheory.PartitionPrinciple.Forcing.Names.LabelValues

/-! Construct the label displays from membership tests at an index,
including the test for membership in a supported name for X.
The action on positions is trivial even when it moves the diagram. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]

def HasProfile (J : Ground D I G) {q : D} (v : Vertex (Above q)) (i : I) :=
  ∀ r, r ≤ v.root → (v.has r ↔ J.has r.val i)

structure Positions (J : Ground D I G) (q : D) (H M : Type 1) [Group H]
    [Action H I] [Action H (Above q)] where
  fix : Fixing J q H
  cap : J.Intersections q
  pos : ∀ r : Above q, ∀ i, J.has r.val i → M
  inj : ∀ r i j h k, pos r i h = pos r j k → i = j
  move : ∀ (a : H) r i k h, pos (a • r) (a • i) k = pos r i h

structure Single (J : Ground D I G) (q : D) (H Ω : Type 1)
    [Group H] [Action H Ω] [Action H I] [Action H (Above q)] where
  atD : Ω → Above q → I → Prop
  has : ∀ {u r i}, atD u r i → J.has r.val i
  agree : ∀ {u r t i}, r ≤ t → J.has r.val i → (atD u r i ↔ atD u t i)
  push : ∀ (a : H) u r i, atD (a • u) (a • r) (a • i) ↔ atD u r i

namespace Single
variable (A B : Single J q H Ω) (N : Positions J q H M)

def either : Single J q H Ω where
  atD u r i := A.atD u r i ∨ B.atD u r i
  has := fun h => h.elim A.has B.has
  agree e k := or_congr (A.agree e k) (B.agree e k)
  push _ _ _ _ := or_congr (A.push ..) (B.push ..)

def list (u : Ω) : Listed J q I where
  uses i j := i = j
  has := A.atD u
  within := by rintro r i h _ rfl; exact A.has h
  agree e _ k := A.agree e (k _ rfl)

def labels : Labels J q H Ω I M where
  items := A.list
  cap := N.cap
  push := A.push
  read _ r x := N.pos r x.val (A.has x.property)
  inj _ r _ _ e := Subtype.ext (N.inj r _ _ _ _ e)
  move a _ r _ := N.move a r _ _ _

def carrier (u : Ω) (d : Cone (Above q)) (i : I) := ∃ r, d.seen r ∧ A.atD u r i

omit [OrderedAction H (Above q)] in
theorem carrier_either (u : Ω) (d : Cone (Above q)) (i : I) :
    (A.either B).carrier u d i ↔ A.carrier u d i ∨ B.carrier u d i := by
  constructor
  · rintro ⟨r,a,b|b⟩
    · exact .inl ⟨r,a,b⟩
    exact .inr ⟨r,a,b⟩
  rintro (⟨r,h,w⟩|⟨r,h,w⟩)
  · exact ⟨r,h,.inl w⟩
  exact ⟨r,h,.inr w⟩

def Pool (M : Type 1) (u : Ω) (v : Vertex (Above q)) :=
  ∃ f : M → I, Function.Injective f ∧ ∀ l, A.atD u v.root (f l) ∧ HasProfile J v (f l)

omit [OrderedAction H (Above q)] in
theorem pool_mono {A B : Single J q H Ω} {u : Ω} {v : Vertex (Above q)}
    (h : A.Pool M u v) (e : ∀ i, A.atD u v.root i → B.atD u v.root i) : B.Pool M u v :=
  let ⟨f,k,t⟩ := h
  ⟨f,k,fun x => ⟨e _ (t x).1,(t x).2⟩⟩

theorem profile (u : Ω) (v : Vertex (Above q))
    (x : ((A.labels N).display.localAt u).atD v.root) :
    ((A.labels N).display.localAt u).support x = v ↔ HasProfile J v x.val := by
  refine ((A.list u).exact N.cap v x).trans ?_
  constructor
  · exact fun h s e => ⟨fun k => (h s e).mp k _ rfl, fun k => (h s e).mpr (fun _ w => w ▸ k)⟩
  exact fun h s e => ⟨fun k _ w => w ▸ (h s e).mp k,fun k => (h s e).mpr (k _ rfl)⟩

theorem realizes {u : Ω} {v : Vertex (Above q)} (h : A.Pool M u v) :
    ∃ f : M → ((A.labels N).display.localAt u).Exact v, Function.Injective f := by
  obtain ⟨f,k,t⟩ := h
  refine ⟨fun x => ⟨⟨f x,(t x).1⟩,(A.profile N u v _).mpr (t x).2⟩,?_⟩
  exact fun _ _ e => k (congrArg (fun z => z.val.val) e)


variable {X : Table J κ}

theorem anchored {p : D} {i : I} (h : Supports p X) (v : J.has p i) :
    Invariant p (X i) := by
  intro g fix t a
  have z := (sent g X t i).mpr a
  rw [h g fix,fix _ v] at z
  exact z

def subset (L : Fixing J q H) (sig : Readout H Ω I κ) (h : Supports q X) :
    Single J q H Ω where
  atD u r i := J.has r.val i ∧ Sees (sig.bit u) r.val (X i)
  has := And.left
  agree := by
    intro u r t i e w
    exact ⟨fun k => ⟨J.mono e w,k.2.up e⟩,
      fun k => ⟨w,k.2.down e (anchored (h.up r.over) w)⟩⟩
  push := by
    intro a u r i
    rw [L.acts,L.index,J.moved]
    refine and_congr_right ?_
    intro _
    have z := L.moves sig a u
    constructor
    · rintro ⟨t,w,l,b⟩
      have k := (sent (Inv.inv (L.perm a)) X t (L.perm a • i)).mpr b
      rw [h _ (L.fix a).inv,cancelAct] at k
      exact ⟨Inv.inv (L.perm a) • t,
        (congrArg (Inv.inv (L.perm a) • ·) w).trans (cancelAct _ _),l.move z.inv,k⟩
    rintro ⟨t,w,l,b⟩
    have k := (sent (L.perm a) X t i).mpr b
    rw [h _ (L.fix a)] at k
    exact ⟨L.perm a • t,congrArg (L.perm a • ·) w,l.move z,k⟩

omit [OrderedAction H (Above q)] in
theorem subset_value (L : Fixing J q H) (sig : Readout H Ω I κ) (h : Supports q X)
    (u : Ω) {d : Cone (Above q)} (cover : ∀ i, ∃ r, d.seen r ∧ J.has r.val i) :
    (subset L sig h).carrier u d = value (sig.bit u) d X := by
  funext i
  apply propext
  constructor
  · rintro ⟨r,l,_,a⟩
    exact ⟨r,l,a⟩
  intro z
  obtain ⟨r,l,w⟩ := cover i
  exact ⟨r,l,w,Hits.here l z (anchored (h.up r.over) w)⟩

end Single
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Single.subset_value
