import FJ.SetTheory.PartitionPrinciple.Forcing.Coverage

/-!
The vertical restriction associated with a full placement q embedded
in r. It retains every parent of r and just the children over parents
of q. This description makes it commute with intersection.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open Point
namespace Tile

variable {kind : I → Bool} {p q r s t d u : Tile P T I kind} {i j k : I} {a b : P}

theorem subset (a : s ≤ t) : ∀ i, s.contains i → t.contains i :=
  fun _ e => (sites P T kind).mono a e

theorem reflects (a : s ≤ t) (b : r ≤ t)
    (k : ∀ i, s.contains i → r.contains i) : s ≤ r := by
  obtain ⟨f,u⟩ := a
  obtain ⟨g,v⟩ := b
  obtain ⟨w,e,l⟩ := System.idAt (P := P) s.level
  obtain ⟨i,m⟩ := (s.positions (.inr w)).mp (leOfEq l.symm)
  have x : g ≤ f*w := (v.onImage (u.carry m)).mp (k i ⟨_,m⟩)
  rw [System.rightUnit e (l.trans u.fromLevel.symm)] at x
  exact (v.factors u).mp x

def Edge (t : Tile P T I kind) (i j : I) :=
  ∃ p, t.puts (.inr p) i ∧ t.puts (.inl (root p)) j

theorem Edge.single (a : t.Edge i j) (b : t.Edge i k) : j = k := by
  obtain ⟨p,u,v⟩ := a
  obtain ⟨q,e,l⟩ := b
  have z := Sum.inr.inj (t.faithful u e)
  exact t.single (z ▸ v) l

theorem Edge.later (a : s.Edge i j) (k : s ≤ t) : t.Edge i j := by
  obtain ⟨p,u,v⟩ := a
  obtain ⟨f,w⟩ := k
  have h : fits f p := System.fitsIff.mpr (w.allowedAt u)
  exact ⟨_,w.carry u,by rw [System.mulRoot h]; exact w.carry v⟩

theorem Edge.source (e : s.Edge i j) : s.contains i := let ⟨_,u,_⟩ := e; ⟨_,u⟩
theorem Edge.target (e : s.Edge i j) : s.contains j := let ⟨_,_,u⟩ := e; ⟨_,u⟩
theorem Edge.child (e : s.Edge i j) : kind i = false := let ⟨_,u,_⟩ := e; s.typed u
theorem Edge.parent (e : s.Edge i j) : kind j = true := let ⟨_,_,u⟩ := e; s.typed u

theorem casesAt (e : s.contains i) : kind i = true ∨ ∃ j, s.Edge i j := by
  obtain ⟨x,h⟩ := e
  cases x with
  | inl => exact .inl (s.typed h)
  | inr p =>
    obtain ⟨j,u⟩ := (s.positions (.inl (root p))).mp True.intro
    exact .inr ⟨j,p,h,u⟩

theorem Edge.earlier (e : t.Edge i j) (h : s ≤ t) (v : s.contains i) : s.Edge i j := by
  rcases casesAt v with u|⟨k,l⟩
  · rw [e.child] at u; contradiction
  · exact (l.later h).single e ▸ l

theorem fromFull {q : Tile P T I kind} (h : q.Full) (a : q.Along r b) :
    root b = endpt b := by
  rw [← System.sourceEq,a.fromLevel,show q.level = 1 from h,Monoid.mulOne]

structure Window (q r s : Tile P T I kind) : Prop where
  over : q ≤ s
  under : s ≤ r
  parents : ∀ {i}, kind i = true → r.contains i → s.contains i
  children : ∀ {i j}, r.Edge i j → (s.contains i ↔ q.contains j)

theorem existsWindowAt (h : q.Full) (z : q.Along r b) :
    ∃ s, Window q r s ∧ ∃ f, s.Along r f ∧ endpt f = 1 ∧ root f = endpt b := by
  obtain ⟨f,l,m⟩ := System.idAt (P := P) (endpt b)
  have e := fromFull h z
  have u := r.subAlong (f := f) (by rw [m,← e]; exact z.into)
  have a' : f ≤ b := (System.whole l).mpr (leOfEq (m.trans e.symm))
  refine ⟨_,⟨(u.factors z).mp a',u.below,?_,?_⟩,f,u,l,m⟩
  · rintro i k ⟨x,t⟩
    apply (u.onImage t).mpr
    cases x with
    | inl x =>
      change endpt f ≤ x
      rw [l]; exact HorizontalProbe.initial _
    | inr x =>
      have c : kind i = false := r.typed t
      rw [c] at k; contradiction
  · rintro i j ⟨g,k,v⟩
    rw [u.onImage k,z.onImage v]
    change f ≤ g ↔ endpt b ≤ root g
    rw [System.whole l,m]

theorem Window.route (a : Window q r s) (b : Window q t u) (h : r ≤ t) :
    s ≤ u ∧ (sites P T kind).Separated s r u := by
  have p : s ≤ u := by
    apply reflects (trans a.under h) b.under
    intro i m
    rcases casesAt m with k|⟨j,e⟩
    · exact b.parents k (subset (trans a.under h) _ m)
    · have d := e.later a.under
      exact (b.children (d.later h)).mpr ((a.children d).mp m)
  refine ⟨p,?_⟩
  intro i m n
  rcases casesAt (s := r) m with k|⟨j,e⟩
  · exact a.parents k m
  exact (a.children e).mpr ((b.children (e.later h)).mp n)

theorem Window.unique (a : Window q r s) (b : Window q r u) : s = u :=
  Order.antisymm (a.route b Order.rfl).1 (b.route a Order.rfl).1


theorem existsWindow (h : q.Full) (a : q ≤ r) : ∃ s, Window q r s := by
  obtain ⟨_,z⟩ := a
  obtain ⟨s,u,_⟩ := existsWindowAt h z
  exact ⟨s,u⟩

theorem Window.vertical (h : q.Full) (b : q.Along r a) (w : Window q r s) :
    ∃ f, s.Along r f ∧ endpt f = 1 ∧ root f = endpt a := by
  obtain ⟨t,v,k⟩ := existsWindowAt h b
  exact w.unique v ▸ k

end Tile
end
end DiagramForcing
#print axioms DiagramForcing.Tile.Window.route
