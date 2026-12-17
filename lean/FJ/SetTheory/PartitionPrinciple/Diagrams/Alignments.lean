import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
The passage from horizontal descent to a countable family of codes
for symmetries, modulo agreement on a tail diagram.
Only positions and their indices are used here. The positions are
viewed inside the full diagram by vertical inclusion.
-/

namespace DiagramAlignments
open LiftedProbe Data
open Order (trans)

variable {P H : Type 1} [Horizontal H] [Data P H]

/-- The part of the diagram structure used for the symmetry calculation.
The number of lifted letters is irrelevant in this file. -/
class Cones (P : Type 1) (H : outParam (Type 1)) [Horizontal H] [Data P H] : Prop where
  horiz : ∀ {x y : P}, x ≤ y → hor x ≤ hor y
  active : ∀ {x y : P}, x ≤ y → act x ≤ act y
  vertical : ∀ {x y z : P}, x ≤ y → x ≤ z → hor y = hor x → act y ≤ act z → y ≤ z
  factor : ∀ {p r : P}, p ≤ r → ∃ u, Fits p u ∧ r = p*u
  actProduct : ∀ {p u : P}, Fits p u → act (p*u) = hor p * act u
  horProduct : ∀ {p u : P}, Fits p u → hor (p*u) = hor p * hor u
  sameLeft : ∀ {p q x : P}, p ≤ q → hor q = hor p → Fits p x → Fits q x → p*x = q*x
  intersection : ∀ {p q : P}, Compatible p q →
    ∃ j, Join p q j ∧ Join (hor p) (hor q) (hor j)

theorem fromProbe [Rules P H] : Cones P H where
  horiz := Algebra.horiz
  active := Algebra.active
  vertical := Algebra.vertical
  factor := Algebra.factor
  actProduct := Algebra.mulAct
  horProduct := Algebra.mulHor
  sameLeft := Algebra.sameLeft
  intersection k := by
    obtain ⟨j,h⟩ := continuation k
    exact ⟨j,h.diagram,h.horizontal⟩

/-- A directed ideal, expressed without requiring a chosen join function. -/
structure Ideal (P : Type 1) [Order P] where
  mem : P → Prop
  nonempty : ∃ p, mem p
  lower : ∀ {p q}, p ≤ q → mem q → mem p
  directed : ∀ {p q}, mem p → mem q → ∃ r, mem r ∧ p ≤ r ∧ q ≤ r

structure Path (U : Ideal P) where
  atStep : Nat → P
  inside : ∀ i, U.mem (atStep i)
  mono : ∀ {i j}, i ≤ j → atStep i ≤ atStep j
  cofinal : ∀ {p}, U.mem p → ∃ i, p ≤ atStep i

variable [Cones P H]
open Cones

/-- Two cofinal coordinates force cofinality of positions, even if
there are many positions over the same horizontal coordinate. -/
theorem cofinalOfCoordinates (U : Ideal P) (f : Nat → P) (inside : ∀ i, U.mem (f i))
    (mono : ∀ {i j}, i ≤ j → f i ≤ f j)
    (horCof : ∀ p, U.mem p → ∃ i, hor p ≤ hor (f i))
    (actCof : ∀ p, U.mem p → ∃ i, act p ≤ act (f i)) :
    ∀ p, U.mem p → ∃ i, p ≤ f i := by
  intro p hp
  obtain ⟨i,hi⟩ := horCof p hp
  obtain ⟨w,hw,pw,iw⟩ := U.directed hp (inside i)
  obtain ⟨j,hj,hh⟩ := intersection ⟨w,pw,iw⟩
  have uj := U.lower (hj.least pw iw) hw
  obtain ⟨k,hk⟩ := actCof j uj
  have a := mono (Nat.le_max_left i k)
  have b := mono (Nat.le_max_right i k)
  exact ⟨max i k, trans hj.left
    (vertical hj.right a (hh.lowerOfLe hi) (trans hk (active b)))⟩

variable {I : Type 1}

/-- The ambient placement, restricted to either sort of position. -/
structure Placement (P H I : Type 1) where
  parent : H → I
  child : P → I

namespace Placement
variable (r : Placement P H I)

def inDiagram (p : P) (i : I) : Prop :=
  (∃ y, hor p ≤ y ∧ r.parent y = i) ∨ (∃ v, p ≤ v ∧ r.child v = i)

structure Match (π : I → I) (p q : P) : Prop where
  parents : ∀ x, π (r.parent (hor p * x)) = r.parent (hor q * x)
  children : ∀ u, Fits p u → Fits q u ∧ π (r.child (p*u)) = r.child (q*u)

/-- A later alignment goes through the chosen join j. All indices
on that later source are already sent to the same indices by both maps. -/
theorem sameTail {π σ : I → I} {p q q' j y : P}
    (e : hor q = hor q') (m : r.Match π p q) (n : r.Match σ p q')
    (join : Join q q' j) (hj : Join (hor q) (hor q') (hor j))
    (h : p ≤ y) (hits : ∃ u, Fits p u ∧ y = p*u ∧ j ≤ q*u)
    (i : I) (hi : r.inDiagram y i) : π i = σ i := by
  rcases hi with ⟨z,hz,rfl⟩ | ⟨w,hw,rfl⟩
  · obtain ⟨u,rfl⟩ := Horizontal.right (trans (horiz h) hz)
    rw [m.parents, n.parents, e]
  · obtain ⟨u,fu,yu,ju⟩ := hits
    obtain ⟨v,fv,rfl⟩ := factor (trans h hw)
    have u_v : act u ≤ act v := by
      have a : act (p*u) ≤ act (p*v) := active (yu ▸ hw)
      rw [actProduct fu, actProduct fv] at a
      exact (Horizontal.prefLe _).mp a
    have qj : hor j = hor q := hj.symm.lowerOfLe (leOfEq e.symm)
    have qj' : hor j = hor q' := qj.trans e
    have jv : Fits j v := by
      unfold Fits
      rw [qj]
      have le := active ju
      rw [actProduct (m.children u fu).1] at le
      exact trans le ((Horizontal.prefLe _).mpr u_v)
    rw [(m.children v fv).2, (n.children v fv).2,
        sameLeft join.left qj (m.children v fv).1 jv,
        sameLeft join.right qj' (n.children v fv).1 jv]

end Placement


variable {U : Ideal P} (f : Path U) (r : Placement P H I)

/-- Alignment of every translated chain with the chosen vertex.
The last field is cofinality of the translated chain written in
right factors. It imposes no bound on the size of the alignment set. -/
structure Align (π : I → I) where
  aligned : Nat → P → Prop
  start : ∃ l g, aligned l g
  inside : ∀ {l g}, aligned l g → U.mem g
  moves : ∀ {l g}, aligned l g → r.Match π (f.atStep l) g
  later : ∀ {l g}, aligned l g → ∀ N,
    ∃ k u, l ≤ k ∧ Fits (f.atStep l) u ∧ f.atStep k = f.atStep l * u ∧
      aligned k (g*u) ∧ f.atStep N ≤ g*u

/-- The horizontal property used at a birth stage. A new divisor of
a base element has a gate below the latter. Crossing it by an old
right factor lowers the birth stage. -/
structure Base where
  list : Nat → H
  earlier : H → H → Prop
  wf : WellFounded earlier
  gate : ∀ x N, x ≤ hor (f.atStep N) → (∃ i, x = list i) ∨
    ∃ u, u ≤ hor (f.atStep N) ∧ ∀ l k, l ≤ k → ∀ d,
      hor (f.atStep l)*d = hor (f.atStep k) → u ≤ x*d → earlier (x*d) x

variable {f r}
variable {π σ : I → I}

theorem inBase (b : Base f) (c : Align f r π) :
    ∃ code : Nat × Nat, ∃ g, c.aligned code.1 g ∧ hor g = b.list code.2 := by
  suffices ∀ x, (∃ l g, c.aligned l g ∧ hor g = x) →
      ∃ code : Nat × Nat, ∃ g, c.aligned code.1 g ∧ hor g = b.list code.2 by
    obtain ⟨l,g,h⟩ := c.start
    exact this (hor g) ⟨l,g,h,rfl⟩
  intro x
  induction x using b.wf.induction with
  | h x ih =>
    rintro ⟨l,g,lg,rfl⟩
    obtain ⟨N,gn⟩ := f.cofinal (c.inside lg)
    rcases b.gate _ N (horiz gn) with ⟨i,hi⟩ | ⟨u,un,drop⟩
    · exact ⟨(l,i),g,lg,hi⟩
    obtain ⟨k,v,lk,hv,ev,kg,ng⟩ := c.later lg N
    have hg := (c.moves lg).children v hv
    have h := trans un (horiz ng)
    rw [horProduct hg.1] at h
    have e : hor (f.atStep l)*hor v = hor (f.atStep k) := (horProduct hv).symm.trans
      (congrArg hor ev.symm)
    exact ih _ (drop l k lk (hor v) e h) ⟨k,g*v,kg,horProduct hg.1⟩

theorem eventuallyAgree (c : Align f r π) (d : Align f r σ)
    {l : Nat} {g g' : P} (a : c.aligned l g) (a' : d.aligned l g')
    (e : hor g = hor g') :
    ∃ k, ∀ i, r.inDiagram (f.atStep k) i → π i = σ i := by
  obtain ⟨w,hw,gw,gw'⟩ := U.directed (c.inside a) (d.inside a')
  obtain ⟨j,hj,hh⟩ := intersection ⟨w,gw,gw'⟩
  obtain ⟨N,wn⟩ := f.cofinal hw
  obtain ⟨k,u,lk,fu,ku,_,nu⟩ := c.later a N
  refine ⟨k, r.sameTail e (c.moves a) (d.moves a') hj hh (f.mono lk) ?_⟩
  exact ⟨u,fu,ku,trans (hj.least gw gw') (trans wn nu)⟩

/-- Equality of two codes forces agreement on all indices in a
tail diagram. Applied to the stabilizer, this bounds its quotient
by the increasing union of pointwise fixers. -/
theorem countableCodes {G : Type 1} (b : Base f) (apply : G → I → I)
    (c : ∀ g, Align f r (apply g)) :
    ∃ code : G → Nat × Nat, ∀ g h, code g = code h →
      ∃ k, ∀ i, r.inDiagram (f.atStep k) i → apply g i = apply h i := by
  let label := fun g => Classical.choose (inBase b (c g))
  have spec : ∀ g, ∃ p, (c g).aligned (label g).1 p ∧ hor p = b.list (label g).2 :=
    fun g => Classical.choose_spec (inBase b (c g))
  refine ⟨label,?_⟩
  intro g h e
  have s := spec g
  rw [e] at s
  obtain ⟨p,a,bp⟩ := s
  obtain ⟨q,d,bq⟩ := spec h
  exact eventuallyAgree (c g) (c h) a d (bp.trans bq.symm)

end DiagramAlignments
#print axioms DiagramAlignments.fromProbe
#print axioms DiagramAlignments.cofinalOfCoordinates
#print axioms DiagramAlignments.countableCodes
