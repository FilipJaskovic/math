import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Inclusions

/-! Directed limits of conservative order embeddings. We build the
quotient and the induced comparisons. Functions on one or two elements
can be transferred by computing at a common stage. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


class Index (I : Type 1) extends Order I where
  first : I
  later : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k

structure Series (I : Type 1) [Index I] where
  X : I → Type 1
  [ordered : ∀ i, Order (X i)]
  lift : ∀ {i j}, i ≤ j → EmbedOrder (X i) (X j)
  unit : ∀ {i} (x : X i), (lift Order.rfl).run x = x
  through : ∀ {i j k} (a : i ≤ j) (b : j ≤ k) (x : X i),
    (lift b).run ((lift a).run x) = (lift (trans a b)).run x

attribute [instance] Series.ordered

variable {I : Type 1} [Index I] {i j k : I}
namespace Series
variable (F : Series I)

abbrev up (a : i ≤ j) : F.X i → F.X j := (F.lift a).run

def same (u v : Σ i, F.X i) :=
  ∃ (k : I) (a : u.1 ≤ k) (b : v.1 ≤ k), F.up a u.2 = F.up b v.2

theorem sameAt {u v : Σ i, F.X i} (h : F.same u v)
    (a : u.1 ≤ k) (b : v.1 ≤ k) : F.up a u.2 = F.up b v.2 := by
  obtain ⟨l,s,t,w⟩ := h
  obtain ⟨m,p,q⟩ := Index.later l k
  apply (F.lift q).inj
  have r := congrArg (F.lift p).run w
  unfold up at *
  rwa [F.through,F.through] at r ⊢

def relation : Setoid (Σ i, F.X i) where
  r := F.same
  iseqv := {
    refl u := ⟨u.1,Order.rfl,Order.rfl,rfl⟩
    symm := by
      rintro u v ⟨l,s,t,w⟩
      exact ⟨l,t,s,w.symm⟩
    trans := by
      intro u v w a b
      obtain ⟨l,s,t⟩ := Index.later u.1 v.1
      obtain ⟨m,p,q⟩ := Index.later l w.1
      exact ⟨m,trans s p,q,(F.sameAt a (trans s p) (trans t p)).trans
        (F.sameAt b (trans t p) q)⟩ }

def Limit := Quotient F.relation

def inc (i : I) (x : F.X i) : F.Limit := Quotient.mk F.relation ⟨i,x⟩

theorem represented (x : F.Limit) : ∃ i y, x = F.inc i y := by
  obtain ⟨⟨i,y⟩,e⟩ := Quotient.exists_rep x
  exact ⟨i,y,e.symm⟩

theorem inject {x y : F.X i} (h : F.inc i x = F.inc i y) : x = y :=
  (F.lift (Order.rfl (a := i))).inj <|
    F.sameAt (u := ⟨i,x⟩) (v := ⟨i,y⟩) (Quotient.exact h) Order.rfl Order.rfl

theorem move (a : i ≤ j) (x : F.X i) : F.inc j (F.up a x) = F.inc i x :=
  Quotient.sound (show F.same ⟨j,_⟩ ⟨i,x⟩ from ⟨j,Order.rfl,a,F.unit _⟩)


theorem above (i : I) (z : F.Limit) : ∃ (j : I) (_ : i ≤ j) (t : F.X j), z = F.inc j t := by
  obtain ⟨l,x,rfl⟩ := F.represented z
  obtain ⟨j,p,q⟩ := Index.later i l
  exact ⟨j,p,_,(F.move q x).symm⟩

theorem common (G : Series I) (x : F.Limit) (y : G.Limit) :
    ∃ i, ∃ a b, x = F.inc i a ∧ y = G.inc i b := by
  obtain ⟨i,u,rfl⟩ := F.represented x
  obtain ⟨j,p,v,rfl⟩ := G.above i y
  exact ⟨j,_,v,(F.move p u).symm,rfl⟩

theorem pair (x y : F.Limit) :
    ∃ i, ∃ a b, x = F.inc i a ∧ y = F.inc i b := F.common F x y

theorem three (x y z : F.Limit) :
    ∃ i, ∃ a b c, x = F.inc i a ∧ y = F.inc i b ∧ z = F.inc i c := by
  obtain ⟨i,u,v,rfl,rfl⟩ := F.pair x y
  obtain ⟨j,p,t,rfl⟩ := F.above i z
  exact ⟨j,_,_,t,(F.move p u).symm,(F.move p v).symm,rfl⟩

instance le : LE F.Limit where
  le x y := ∃ i, ∃ a b, x = F.inc i a ∧ y = F.inc i b ∧ a ≤ b

theorem order {x y : F.X i} : F.inc i x ≤ F.inc i y ↔ x ≤ y := by
  refine ⟨?_,fun h => ⟨i,x,y,rfl,rfl,h⟩⟩
  rintro ⟨j,a,b,p,q,k⟩
  obtain ⟨l,f,g⟩ := Index.later i j
  have u := F.inject ((F.move f x).trans (p.trans (F.move g a).symm))
  have v := F.inject ((F.move f y).trans (q.trans (F.move g b).symm))
  apply (F.lift f).cmp.mp
  unfold up at u v
  rw [u,v]
  exact (F.lift g).mono k

instance limitOrder : Order F.Limit where
  rfl := by
    intro x
    obtain ⟨i,a,rfl⟩ := F.represented x
    exact F.order.mpr Order.rfl
  trans := by
    intro x y z k l
    obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := F.three x y z
    exact F.order.mpr (trans (F.order.mp k) (F.order.mp l))
  antisymm := by
    intro x y k l
    obtain ⟨i,a,b,rfl,rfl⟩ := F.pair x y
    exact congrArg (F.inc i) (Order.antisymm (F.order.mp k) (F.order.mp l))

def toLimit (i : I) : EmbedOrder (F.X i) F.Limit where
  run := F.inc i
  cmp := F.order
  refine := by
    intro a b r k l
    obtain ⟨j,p,t,rfl⟩ := F.above i r
    rw [← F.move p a] at k
    rw [← F.move p b] at l
    obtain ⟨u,c,d,e⟩ := (F.lift p).refine (F.order.mp k) (F.order.mp l)
    exact ⟨u,c,d,by rw [← F.move p u]; exact F.order.mpr e⟩


variable {F} {G : Series I} (f : ∀ i, F.X i → G.X i)
  (acts : ∀ {i j} (p : i ≤ j) (x : F.X i), f j (F.up p x) = G.up p (f i x))

def unary (x : F.Limit) : G.Limit :=
  let i := (F.represented x).choose
  let u : F.X i := (F.represented x).choose_spec.choose
  G.inc i (f i u)

include acts in
theorem eval {x : F.X i} : unary f (F.inc i x) = G.inc i (f i x) := by
  generalize e : F.inc i x = z
  let j := (F.represented z).choose
  let y : F.X j := (F.represented z).choose_spec.choose
  have a : z = F.inc j y := (F.represented z).choose_spec.choose_spec
  obtain ⟨l,p,q⟩ := Index.later i j
  have b := F.inject ((F.move p x).trans ((e.trans a).trans (F.move q y).symm))
  change G.inc j (f j y) = _
  rw [← G.move p,← G.move q,← acts,← acts,b]

variable (op : ∀ i, F.X i → F.X i → F.X i)
  (distr : ∀ {i j} (p : i ≤ j) (x y : F.X i),
    op j (F.up p x) (F.up p y) = F.up p (op i x y))

def binary (x y : F.Limit) : F.Limit :=
  let i := (F.pair x y).choose
  let a : F.X i := (F.pair x y).choose_spec.choose
  let b : F.X i := (F.pair x y).choose_spec.choose_spec.choose
  F.inc i (op i a b)

include distr in
theorem applied {x y : F.X i} :
    binary op (F.inc i x) (F.inc i y) = F.inc i (op i x y) := by
  generalize e : F.inc i x = s
  generalize h : F.inc i y = t
  let j := (F.pair s t).choose
  let a : F.X j := (F.pair s t).choose_spec.choose
  let b : F.X j := (F.pair s t).choose_spec.choose_spec.choose
  obtain ⟨l,p,q⟩ := Index.later i j
  have z : s = F.inc j a ∧ t = F.inc j b :=
    (F.pair s t).choose_spec.choose_spec.choose_spec
  have r := F.inject ((F.move p x).trans ((e.trans z.1).trans (F.move q a).symm))
  have w := F.inject ((F.move p y).trans ((h.trans z.2).trans (F.move q b).symm))
  change F.inc j (op j a b) = _
  rw [← F.move p,← F.move q,← distr,← distr,r,w]

end Series
end
end DiagramStage

#print axioms DiagramStage.Series.toLimit
#print axioms DiagramStage.Series.applied
