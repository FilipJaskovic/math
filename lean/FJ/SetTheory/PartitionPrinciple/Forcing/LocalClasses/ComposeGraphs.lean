import FJ.SetTheory.PartitionPrinciple.Forcing.LocalInjections

/-!
Combining the two injections in each case takes no simultaneous
choices in the symmetric model. We keep the graphs as relations.
-/
namespace Assemble
open DiagramSelection DiagramForcing.Ground

variable {I Y Z M : Type 1}
variable {X P O : I → Prop} {Q : Y → Prop} {f : Y → I → Prop}
  {g : I → Z → Prop}

def compose (f : Y → I → Prop) (g : I → Z → Prop) (x z) := ∃ i, f x i ∧ g i z

theorem Injects.comp {T : Z → Prop} (a : Injects Q P f) (b : Injects P T g) :
    Injects Q T (compose f g) where
  defined y := by
    constructor
    · intro h
      obtain ⟨i,h⟩ := (a.defined _).mp h
      obtain ⟨z,k⟩ := (b.defined _).mp (a.within h)
      exact ⟨z,i,h,k⟩
    · rintro ⟨_,i,l,_⟩
      exact (a.defined _).mpr ⟨i,l⟩
  within := by rintro _ _ ⟨_,_,t⟩; exact b.within t
  function := by
    rintro _ _ _ ⟨i,p,q⟩ ⟨j,u,v⟩
    cases a.function p u
    exact b.function q v
  unique := by
    rintro _ _ _ ⟨i,p,q⟩ ⟨j,u,v⟩
    cases b.unique q v
    exact a.unique p u

/-- Select from each nonempty fibre by its set of available positions. -/
theorem selectByCode (p : Test.Pick M) (x : I → Prop) (r : I → Y)
    (code : ∀ i, x i → M)
    (inj : ∀ i j h k, code i h = code j k → i = j) :
    ∃ j, Injects (image x r) x j := by
  let codes (y : Y) (m : M) := ∃ i h, r i = y ∧ code i h = m
  have ready (y) (e : image x r y) : ∃ m, codes y m := by
    obtain ⟨i,h,u⟩ := e
    exact ⟨_,i,h,u,rfl⟩
  let j (y : Y) (i : I) := ∃ (h : x i) (e : image x r y),
    r i = y ∧ code i h = (p _ (ready y e)).val
  refine ⟨j,?_,?_,?_,?_⟩
  · intro y
    constructor
    · intro e
      obtain ⟨i,h,k,l⟩ := (p _ (ready y e)).property
      exact ⟨i,h,e,k,l⟩
    · rintro ⟨_,_,e,_⟩
      exact e
  · rintro _ _ ⟨h,_⟩
    exact h
  · rintro _ i j ⟨h,_,_,a⟩ ⟨k,_,_,b⟩
    exact inj i j h k (a.trans b.symm)
  · rintro _ _ _ ⟨_,_,a,_⟩ ⟨_,_,b,_⟩
    exact a.symm.trans b


def twoCopies (O : I → Prop) (x : Packet DiagramForcing.Two PUnit.{2} I) := ∀ e, O (x.data e)

def send (P O : I → Prop) (h : I → I → Prop) (i : I) (x : Packet DiagramForcing.Two PUnit.{2} I) :=
  (x.tag = DiagramForcing.Two.hi ∧ h i (x.data PUnit.unit)) ∨
    (x.tag = DiagramForcing.Two.lo ∧ ¬P i ∧ O i ∧ i = x.data PUnit.unit)

theorem separate {h : I → I → Prop} (disj : ∀ i, O i → ¬P i) (inc : Injects P O h) :
    Injects (fun i => P i ∨ O i) (twoCopies O) (send P O h) := by
  have left {i j} (z : h i j) := (inc.defined i).mpr ⟨j,z⟩
  constructor
  · intro i
    constructor
    · intro u
      rcases u with e|e
      · obtain ⟨j,l⟩ := (inc.defined i).mp e
        exact ⟨⟨DiagramForcing.Two.hi,fun _ => j⟩,.inl ⟨rfl,l⟩⟩
      · exact ⟨⟨DiagramForcing.Two.lo,fun _ => i⟩,.inr ⟨rfl,disj _ e,e,rfl⟩⟩
    · rintro ⟨_,(⟨_,z⟩ | ⟨_,_,k,_⟩)⟩
      · exact .inl (left z)
      · exact .inr k
  · rintro i x (⟨_,z⟩ | ⟨_,_,k,e⟩) ⟨⟩
    · exact inc.within z
    · exact e ▸ k
  · rintro i x y (⟨a,z⟩ | ⟨a,n,_,e⟩) (⟨b,w⟩ | ⟨b,m,_,f⟩)
    · exact Packet.ext (a.trans b.symm) (fun ⟨⟩ => inc.function z w)
    · exact (m (left z)).elim
    · exact (n (left w)).elim
    · exact Packet.ext (a.trans b.symm) (fun ⟨⟩ => e.symm.trans f)
  · rintro i j x (⟨a,z⟩ | ⟨a,_,_,e⟩) (⟨b,w⟩ | ⟨b,_,_,f⟩)
    · exact inc.unique z w
    · cases a.symm.trans b
    · cases a.symm.trans b
    · exact e.trans f.symm

theorem high {h : I → I → Prop} {j : Packet DiagramForcing.Two PUnit.{2} I → I → Prop}
    (disj : ∀ i, O i → ¬P i) (source : Injects Q (fun i => P i ∨ O i) f)
    (inc : Injects P O h) (target : Injects (twoCopies O) X j) :
    Injects Q X (compose (compose f (send P O h)) j) :=
  (source.comp (separate disj inc)).comp target

end Assemble
#print axioms Assemble.selectByCode
#print axioms Assemble.Injects.comp
#print axioms Assemble.high
