import FJ.SetTheory.PartitionPrinciple.Forcing.SupplyBounds

/-! A tagged tuple of labels uses the union of its indices. In the
quotient proof one only needs a pair, or two copies of a single label. -/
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

structure Packet (K E I : Type 1) where
  tag : K
  data : E → I

namespace Packet
variable {K E : Type 1}

instance : Action H (Packet K E I) where
  smul a x := ⟨x.tag,fun n => a • x.data n⟩
  ident x := congrArg (Packet.mk x.tag) (funext fun _ => Action.ident _)
  compose a b x := congrArg (Packet.mk x.tag) (funext fun _ => Action.compose a b _)

theorem ext {x y : Packet K E I} (e : x.tag = y.tag) (u : ∀ i, x.data i = y.data i) : x = y := by
  cases x
  cases y
  exact mk.injEq _ _ _ _ |>.mpr ⟨e,funext u⟩

end Packet

namespace Single
variable {K E : Type 1} (B : Single J q H Ω) (N : Positions J q H M)
    (pack : K → (E → M) → M)
    (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)

def tuples (K E : Type 1) (u : Ω) : Listed J q (Packet K E I) where
  uses x i := ∃ n, x.data n = i
  has r x := ∀ n, B.atD u r (x.data n)
  within := by rintro r x h _ ⟨n,rfl⟩; exact B.has (h n)
  agree e x k := forall_congr' fun n => B.agree e (k _ ⟨n,rfl⟩)

def tagged : Labels J q H Ω (Packet K E I) M where
  items := B.tuples K E
  cap := N.cap
  push a u r x := forall_congr' fun i => B.push a u r (x.data i)
  read _ r x := pack x.val.tag (fun i => N.pos r _ (B.has (x.property i)))
  inj := by
    intro u r x y h
    obtain ⟨e,t⟩ := inj h
    exact Subtype.ext (Packet.ext e (fun i => N.inj r _ _ _ _ (congrFun t i)))
  move a _ r x := congrArg (pack x.val.tag) (funext fun _ => N.move a r _ _ _)


theorem tag_occurs (u : Ω) (v : Vertex (Above q))
    (x : ((B.tagged N pack inj).display.localAt u).Exact v) (r : Above q) (e : r ≤ v.root) :
    v.has r ↔ ∀ n, J.has r.val (x.val.val.data n) := by
  have h := ((B.tuples K E u).exact N.cap v x.val).mp x.property r e
  constructor
  · exact fun p i => h.mp p _ ⟨i,rfl⟩
  intro l
  apply h.mpr
  rintro _ ⟨i,rfl⟩
  exact l i

variable {w : Window J q H}

/-- A tuple of parents is still retained at the vertical restriction. -/
theorem tags_near (P : Parents w) (L : Fixing J q H) :
    Limited (((P.singles (Ω:=Ω) L).tagged N pack inj).display) w.flat := by
  rintro u v ⟨x⟩
  refine ((P.singles L).tag_occurs N pack inj u v x _ (w.below _)).mpr ?_
  exact fun i => P.retained _ _ (x.val.property i).1 (x.val.property i).2

theorem tags_far (L : Fixing J q H) (i : E) :
    Limited (((w.outside (Ω:=Ω) L).tagged N pack inj).display) (fun v => ¬w.flat v) := by
  rintro u v ⟨x⟩ e
  exact (x.val.property i).2 (((w.outside L).tag_occurs N pack inj u v x _ (w.below _)).mp e i)

omit [OrderedAction H (Above q)] in
theorem joint {u : Ω} {d : Cone (Above q)} {x : Packet K E I}
    (start : ∃ r, d.seen r) (h : ∀ i, B.carrier u d (x.data i)) (l : List E) :
    ∃ r, d.seen r ∧ ∀ i ∈ l, B.atD u r (x.data i) := by
  induction l with
  | nil => exact ⟨_,start.choose_spec,by simp⟩
  | cons i t ih =>
    obtain ⟨r,h₁,y⟩ := h i
    obtain ⟨s,h₂,z⟩ := ih
    obtain ⟨w,e,a,b⟩ := d.common r s h₁ h₂
    refine ⟨w,e,?_⟩
    intro j l
    rcases List.mem_cons.mp l with p|p
    · subst j
      exact (B.agree a (B.has y)).mp y
    exact (B.agree b (B.has (z j p))).mp (z j p)

omit [OrderedAction H (Above q)] in
theorem finite_carrier (u : Ω) {d : Cone (Above q)} (x : Packet K E I)
    (start : ∃ r, d.seen r) (l : List E) (all : ∀ i, i ∈ l) :
    (B.tuples K E u).carrier d x ↔ ∀ n, B.carrier u d (x.data n) := by
  constructor
  · rintro ⟨r,h,y⟩ i
    exact ⟨r,h,y i⟩
  intro h
  obtain ⟨r,e,z⟩ := B.joint (x:=x) start h l
  exact ⟨r,e,fun i => z i (all i)⟩

end Single
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Single.tags_near
#print axioms DiagramForcing.Ground.Single.tags_far
#print axioms DiagramForcing.Ground.Single.finite_carrier
