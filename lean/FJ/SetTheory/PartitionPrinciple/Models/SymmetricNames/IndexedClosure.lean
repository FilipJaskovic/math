import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.IndexedFormulas

/-! Closure properties stated solely for the original lists of
branches. Transfer them to arbitrary presentations of those names.
In the power-set clause, only the traces of the names in X are used. -/
namespace SymmetricTree
open Tree Name
open DiagramForcing LocalClasses
open LiftedProbe (Order)
noncomputable section
variable {C X : Type 1}
namespace Catalogue

variable (B : Catalogue C X)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}
  {n : Nat} {a b : X} {r w : Name C}


open Shelf

def whole (i : X) := ∀ j, B.guard i j = none

def traceCut (R : Basis P C) (m : P → C) (a v : X) :=
  cut R m (B.guard a) (B.sub a) (trace R (B.sub a) (B.tree v))

def selectCut (R : Basis P C) (m : P → C) (a : X) (f : Test X 1) :=
  cut R m (B.guard a) (B.sub a) (fun i => B.check R f (fun _ => B.child a i))

structure Closed (R : Basis P C) (m : P → C) (L : List Material.Task) : Prop where
  join : ∀ a b, B.lists (Shelf.join (B.guard a) (B.sub a) (B.guard b) (B.sub b))
  count : B.lists (constant omega)
  grand : ∀ a, ∃ b, B.whole b ∧ ∀ i j, ∃ k, B.sub (B.child a i) j ≈ₜ B.sub b k
  cuts : ∀ a f, B.lists (B.selectCut R m a f)
  power : ∀ a, ∃ b, B.whole b ∧
    (∀ i, ∃ v, B.sub b i ≈ₜ B.traceCut R m a v) ∧
    (∀ v, ∃ i, B.sub b i ≈ₜ B.traceCut R m a v)
  bounds : ∀ a, ∀ f ∈ L, ∀ v : Fin f.arity → X, ∃ b, B.whole b ∧
    ∀ i p, (∃ y, B.askAt R f v (B.child a i) y p) →
      ∃ j, B.askAt R f v (B.child a i) (B.child b j) p

variable {B} {L : List Material.Task}

theorem allEntries (h : B.whole a) : B.lists (Name.all (B.sub a)) := by
  refine ⟨a,?_⟩
  rw [B.unroll a]
  apply matching.mpr
  exact ⟨fun i => ⟨i,(h i).symm,Eqv.refl _⟩,fun i => ⟨i,(h i).symm,Eqv.refl _⟩⟩

theorem joinMatch (h : node ι s x ≈ₜ B.tree a) (k : node α t y ≈ₜ B.tree b) :
    Shelf.join s x t y ≈ₜ Shelf.join (B.guard a) (B.sub a) (B.guard b) (B.sub b) := by
  obtain ⟨u,v⟩ := matching.mp (B.split h)
  obtain ⟨r,w⟩ := matching.mp (B.split k)
  apply matching.mpr
  constructor
  · rintro (i|j)
    · obtain ⟨m,l⟩ := u i
      exact ⟨.inl m,l⟩
    obtain ⟨m,l⟩ := r j
    exact ⟨.inr m,l⟩
  rintro (i|j)
  · obtain ⟨m,l⟩ := v i
    exact ⟨.inl m,l⟩
  obtain ⟨m,l⟩ := w j
  exact ⟨.inr m,l⟩

theorem cutMatch (R : Basis P C) (m : P → C)
    (h : node ι s x ≈ₜ node α t y) {u : ι → P → Prop} {v : α → P → Prop}
    (k : ∀ i j, x i ≈ₜ y j → u i = v j) :
    cut R m s x u ≈ₜ cut R m t y v := by
  apply matching.mpr
  constructor
  · rintro ⟨⟨i,p⟩,c,d⟩
    obtain ⟨j,b,l⟩ := (matching.mp h).1 i
    change R.live p (s i) at c
    change u i p at d
    rw [b] at c
    rw [k i j l] at d
    exact ⟨⟨(j,p),c,d⟩,rfl,l⟩
  rintro ⟨⟨j,p⟩,c,d⟩
  obtain ⟨i,b,l⟩ := (matching.mp h).2 j
  change R.live p (t j) at c
  change v j p at d
  rw [← b] at c
  rw [← k i j l] at d
  exact ⟨⟨(i,p),c,d⟩,rfl,l⟩


theorem Closed.select (g : B.Closed R m L) : B.shelf.Selections R m := by
  intro ι s x h f
  obtain ⟨a,w⟩ := (show B.lists _ from h)
  apply B.replace _ (g.cuts a (B.test f))
  apply cutMatch R m (B.split w)
  intro i j k
  exact codeTest R f (v:=fun _ => ⟨x i,B.shelf.below h i⟩)
    (e:=fun _ => B.child a j) (fun _ => k)

theorem traceMatch (R : Basis P C) (m : P → C) (h : node ι s x ≈ₜ B.tree a)
    (k : r ≈ₜ B.tree b) :
    cut R m s x (trace R x r) ≈ₜ B.traceCut R m a b := by
  apply cutMatch R m (B.split h)
  intro i j l
  exact congrArg Value.holds (R.memSame l k)

theorem Closed.bounded (g : B.Closed R m L) : B.shelf.Bounded R m := by
  rintro ι s x ⟨a,h⟩
  obtain ⟨b,u,p,q⟩ := g.power a
  refine ⟨X,fun i => trace R x (B.tree i),B.replace ?_ (allEntries u),?_⟩
  · apply matching.mpr
    constructor
    · intro i
      obtain ⟨j,e⟩ := q i
      exact ⟨j,rfl,(traceMatch R m h (Eqv.refl _)).trans e.symm⟩
    intro j
    obtain ⟨i,e⟩ := p j
    exact ⟨i,rfl,(traceMatch R m h (Eqv.refl _)).trans e.symm⟩
  rintro v ⟨i,l⟩
  refine ⟨i,?_⟩
  funext j
  exact congrArg Value.holds (R.memSame (Eqv.refl (x j)) l.symm)

theorem Closed.provides (g : B.Closed R m L) : B.shelf.Provides R L := by
  intro ι s x h f r w
  obtain ⟨a,u⟩ := (show B.lists _ from h)
  obtain ⟨b,k,d⟩ := g.bounds a f r (fun i => B.key (w i))
  refine ⟨B.arity b,fun j => B.entry (B.child b j),allEntries k,?_⟩
  rintro i p ⟨y,e⟩
  obtain ⟨j,_,l⟩ := (matching.mp (B.split u)).1 i
  let v : B.shelf.Old := ⟨x i,B.shelf.below h i⟩
  have t : v.val ≈ₜ B.tree (B.child a j) := l
  rw [sameRequest R f (represents w) t (B.keyEq y)] at e
  obtain ⟨z,o⟩ := d j p ⟨_,e⟩
  refine ⟨z,?_⟩
  rwa [sameRequest R f (represents w) t (y:=B.entry (B.child b z))
    (b:=B.child b z) (Eqv.refl _)]


theorem secondBranch (h : r ≈ₜ B.tree a) (j : branches r) :
    ∃ k, part r j ≈ₜ B.sub a k := by
  cases r with | node ι s x =>
    obtain ⟨k,_,e⟩ := (matching.mp (B.split h)).1 j
    exact ⟨k,e⟩

theorem Closed.grandchildren (g : B.Closed R m L) : B.shelf.Grand := by
  intro ι s x h
  obtain ⟨a,u⟩ := (show B.lists _ from h)
  obtain ⟨b,k,d⟩ := g.grand a
  let I := (i : ι) × branches (x i)
  let z : I → B.shelf.Old := fun j =>
    ⟨_,Shelf.desc (B.shelf.below h j.1) j.2⟩
  let y := Sum.elim z (fun j => B.entry (B.child b j))
  refine ⟨I ⊕ B.arity b,y,B.replace ?_ (allEntries k),fun i l => ⟨.inl ⟨i,l⟩,rfl⟩⟩
  apply matching.mpr
  constructor
  · rintro (⟨i,j⟩|l)
    · obtain ⟨i',_,v⟩ := (matching.mp (B.split u)).1 i
      obtain ⟨j',w⟩ := secondBranch (B:=B) (a:=B.child a i') v j
      obtain ⟨r,e⟩ := d i' j'
      exact ⟨r,rfl,w.trans e⟩
    exact ⟨l,rfl,Eqv.refl _⟩
  exact fun l => ⟨.inr l,rfl,Eqv.refl _⟩

theorem Closed.enough (g : B.Closed R m L) :
    B.shelf.Enough R m L := by
  refine ⟨⟨?_,g.bounded,g.select⟩,g.grandchildren,g.provides,g.count⟩
  rintro ι α s x t y ⟨a,h⟩ ⟨b,k⟩
  exact B.replace (joinMatch h k) (g.join a b)

end Catalogue
end
end SymmetricTree

#print axioms SymmetricTree.Catalogue.Closed.enough
