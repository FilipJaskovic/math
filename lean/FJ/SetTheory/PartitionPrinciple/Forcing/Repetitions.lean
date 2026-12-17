import FJ.SetTheory.PartitionPrinciple.Forcing.Windows

/-! Reading a family of copies on one placement. The test for all
subplacements omitted by the ideal uses both coordinates in the
horizontal case and only the active root in the other case. -/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}

def Matches (v : Vertex (Above q)) (i : I) :=
  ∀ s, s ≤ v.root → (v.has s ↔ s.val.contains i)

def Flat (v : Vertex (Above q)) :=
  ∃ s : Above q, Tile.Window q v.root.val s.val ∧ v.has s

theorem flat_iff {v : Vertex (Above q)} {s : Above q} (w : Tile.Window q v.root.val s.val) :
    Flat v ↔ v.has s := by
  refine ⟨?_,fun h => ⟨s,w,h⟩⟩
  rintro ⟨t,u,h⟩
  have e := u.unique w
  have k : t = s := by cases t; cases s; simp_all only
  exact k ▸ h

def Uses (v : Vertex (Above q)) (f : P) :=
  ∃ s, v.has s ∧ s.val.Along v.root.val f

theorem uses_iff {v : Vertex (Above q)} {f : P} {s : Above q}
    (a : s.val.Along v.root.val f) : Uses v f ↔ v.has s := by
  refine ⟨?_,fun h => ⟨s,h,a⟩⟩
  rintro ⟨t,h,k⟩
  have e := a.sameSource k
  have z : s = t := by cases s; cases t; simp_all only
  exact z.symm ▸ h

structure Repetitions (v : Vertex (Above q)) (p t : Tile P T I kind)
    (α β E : P) (K : Type 1) where
  base : p.Along q E
  anchor : q.Along v.root.val α
  witness : p.Along t β
  marker : K → P
  reach : ∀ i, v.root.val.level ≤ root (marker i)
  domain : ∀ i, source (marker i) = t.level
  common : ∀ i, marker i * β = α * E
  inside : ∀ {f}, Uses v f → ∀ i, f ≤ marker i
  stop : ∀ {f j}, v.root.val.level ≤ root f → f ≤ α → ¬ Uses v f →
    ∀ i, Join f (marker i) j → root j = root (α*E)
  strong : Flat v → ∀ {f j}, v.root.val.level ≤ root f → f ≤ α → ¬ Uses v f →
    ∀ i, Join f (marker i) j → endpt j = endpt (α*E)
  apart : ∀ i l, i ≠ l → Join (marker i) (marker l) (α*E)

namespace Repetitions
variable {v : Vertex (Above q)} (B : Repetitions v p t α β E K)

def atCopy (i : K) := v.root.val.sub (B.reach i)

theorem hits (i : K) : (B.atCopy i).Along v.root.val (B.marker i) :=
  v.root.val.subAlong _

theorem level (i : K) : (B.atCopy i).level = t.level := B.domain i

theorem returns (i : K) : p.Along (B.atCopy i) β := by
  have a : (B.atCopy i).level ≤ root β := by rw [B.level]; exact B.witness.into
  have b := (B.atCopy i).subAlong a
  have l := (B.hits i).through b
  rw [B.common] at l
  have e := l.sameSource (B.anchor.through B.base)
  rw [e] at b
  exact b

theorem underAll (i : K) {s : Above q} (h : v.has s) : B.atCopy i ≤ s.val := by
  obtain ⟨f,k⟩ := (show s.val ≤ v.root.val from v.inside h)
  exact (k.factors (B.hits i)).mp (B.inside ⟨s,h,k⟩ i)

theorem separated (i l : K) (e : i ≠ l) :
    (Tile.sites P T kind).Separated p (B.atCopy i) (B.atCopy l) := by
  intro j a b
  have u := B.hits i
  have w := B.hits l
  obtain ⟨x,d⟩ := u.mono a
  obtain ⟨g,y,z⟩ := System.joins ⟨_,(B.apart i l e).left,(B.apart i l e).right⟩
  have k := y.unique (B.apart i l e)
  rw [k] at z
  exact ((B.anchor.through B.base).onImage d).mpr
    (Point.least (B.apart i l e) z ((u.onImage d).mp a) ((w.onImage d).mp b))

variable {s : Above q} {l : K} {j : I} {f : P}

theorem intersections (a : s.val.Along v.root.val f) (e : (B.atCopy l).contains j)
    (h : s.val.contains j) (n : ¬v.has s) :
    ∃ g x, Join f (B.marker l) g ∧ Join (endpt f) (endpt (B.marker l)) (endpt g) ∧
       root g = root (α*E) ∧ (Flat v → endpt g = endpt (α*E)) ∧
       v.root.val.puts x j ∧ beyond g x := by
  have k := B.hits l
  have m := B.anchor.through B.base
  have fa := (a.factors B.anchor).mpr s.over
  have ak := (B.anchor.factors m).mpr B.base.below
  have mk := (k.factors m).mpr (B.returns l).below
  obtain ⟨g,y,z⟩ := System.joins ⟨_,trans fa ak,mk⟩
  obtain ⟨x,d⟩ := a.mono h
  have b := Point.least y z ((a.onImage d).mp h) ((k.onImage d).mp e)
  have nf := fun t => n ((uses_iff (s := s) a).mp t)
  exact ⟨g,x,y,z,B.stop a.into fa nf l y,fun hh => B.strong hh a.into fa nf l y,d,b⟩

/-- In the high case the child itself need not be in the old diagram
when it is in an intersection, but its parent must be. -/
theorem profile (e : (B.atCopy l).contains j) (fresh : ¬p.contains j)
    (high : ¬ Flat v → ∃ i, (B.atCopy l).Edge j i ∧ ¬ p.contains i) : Matches v j := by
  intro s u
  refine ⟨fun h => Tile.subset (B.underAll l h) j e,?_⟩
  intro a
  apply Classical.byContradiction
  intro miss
  obtain ⟨f,k⟩ := (show s.val ≤ v.root.val from u)
  obtain ⟨g,x,m,_,act,top,z,y⟩ := B.intersections k e a miss
  have pb := B.anchor.through B.base
  by_cases h : Flat v
  · have t := (k.factors pb).mpr (trans B.base.below s.over)
    have w := ((B.hits l).factors pb).mpr (B.returns l).below
    have q' := m.least t w
    have reverse : α*E ≤ g :=
      System.vertical q' Order.rfl (top h).symm (leOfEq act.symm)
    exact fresh ((pb.onImage z).mpr (Holes.before reverse y))
  · obtain ⟨i,c,n⟩ := high h
    obtain ⟨w,r,d⟩ := c.later (B.hits l).below
    have eq := v.root.val.faithful z r
    subst x
    have parent := System.active (show g ≤ w from y)
    rw [act] at parent
    exact n ((pb.onImage d).mpr (trans (System.bound _) parent))

end Repetitions
end
end DiagramForcing

#print axioms DiagramForcing.Repetitions.profile
#print axioms DiagramForcing.Repetitions.separated
