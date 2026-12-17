import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.NamedInput
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.PartialAssembly

/-! The actual domain is a set of labels, whereas the interpreted
certificate describes subsets and relations on the ambient alphabet.
Recover comparison on the domain without any choice of representatives. -/

namespace Assemble
open LocalClasses DiagramForcing DiagramSelection
namespace Reduction

variable {B A : Type 1} (b : B → A)

def row (r : B → B → Prop) (x y : A) :=
  ∃ i j, b i = x ∧ b j = y ∧ r i j

theorem reflected (hi : Function.Injective b) {x y : B → Prop}
    (h : image x b = image y b) : x = y := by
  funext i
  apply propext
  constructor
  · intro a
    obtain ⟨j,m,n⟩ := (congrFun h (b i)).mp ⟨i,a,rfl⟩
    exact hi n ▸ m
  intro a
  obtain ⟨j,m,n⟩ := (congrFun h (b i)).mpr ⟨i,a,rfl⟩
  exact hi n ▸ m

theorem section_at (hi : Function.Injective b) (r : B → B → Prop) (i : B) :
    image (r i) b = row b r (b i) := by
  funext a
  apply propext
  constructor
  · rintro ⟨j,x,rfl⟩
    exact ⟨_,_,rfl,rfl,x⟩
  rintro ⟨k,j,e,rfl,z⟩
  exact ⟨j,hi e ▸ z,rfl⟩

theorem restrict (hi : Function.Injective b) {x : B → Prop} {r : B → B → Prop}
    {j : (A → Prop) → A → Prop}
    (t : Injects (image (image x b) (row b r)) (image x b) j) :
    Injects (image x r) x (fun u i => j (image u b) (b i)) := by
  constructor
  · intro z
    constructor
    · rintro ⟨i,e,rfl⟩
      have m : image (image x b) (row b r) (image (r i) b) :=
        ⟨b i,⟨i,e,rfl⟩,(section_at b hi r i).symm⟩
      obtain ⟨y,h⟩ := (t.defined _).mp m
      obtain ⟨k,_,rfl⟩ := t.within h
      exact ⟨k,h⟩
    rintro ⟨k,w⟩
    obtain ⟨_,⟨i,e,rfl⟩,v⟩ := (t.defined _).mpr ⟨_,w⟩
    exact ⟨_,e,reflected b hi ((section_at b hi r i).trans v)⟩
  · intro _ i l
    obtain ⟨i',t',h⟩ := t.within l
    exact hi h ▸ t'
  · exact fun l u => hi (t.function l u)
  exact fun l u => reflected b hi (t.unique l u)

def evidence :=
  ∀ (x : B → Prop) (r : B → B → Prop), (∀ i, x i → r i i) →
    (∀ i j, r i j → x i ∧ x j ∧ r j i) →
    (∀ i j k, r i j → r j k → r i k) →
    ∃ (U : Type 1) (_ : WellOrdered U) (v : ProductName.Values A U),
      v.holds ∧ v.X = image x b ∧ v.E = row b r


theorem ordered {U : Type 1} [WellOrdered U] (v : ProductName.Values A U)
    (k : v.holds) : ∃ j, Injects (image v.X v.E) v.X j := by
  rcases k.1 with small|⟨m,n⟩|⟨m,l,n⟩
  · let options (z : A → Prop) (i : U) := v.X (v.list i) ∧ v.E (v.list i) = z
    let graph (z : A → Prop) (a : A) :=
      ∃ i, options z i ∧ (∀ m, options z m → i ≤ m) ∧ v.list i = a
    refine ⟨graph,?_,?_,?_,?_⟩
    · intro z
      constructor
      · rintro ⟨a,h,rfl⟩
        obtain ⟨i,rfl⟩ := small a h
        obtain ⟨l,r,q⟩ := WellOrdered.least (options (v.E (v.list i))) ⟨i,h,rfl⟩
        exact ⟨_,l,r,q,rfl⟩
      rintro ⟨a,i,h,_,rfl⟩
      exact ⟨_,h⟩
    · rintro _ _ ⟨i,h,_,rfl⟩
      exact h.1
    · rintro _ _ _ ⟨i,h,r,rfl⟩ ⟨j,m,y,rfl⟩
      exact congrArg _ (WellOrdered.antisymm (r j m) (y i h))
    rintro _ _ _ ⟨i,h,_,rfl⟩ ⟨j,m,_,l⟩
    exact h.2.symm.trans ((congrArg v.E l.symm).trans m.2)
  · exact ⟨_,m.comp n⟩
  exact ⟨_,high k.2 m l n⟩

theorem classes (hi : Function.Injective b) (s : evidence b) : Classes B := by
  intro x r l o g
  obtain ⟨U,order,v,k,u,w⟩ := s x r l o g
  obtain ⟨j,m⟩ := ordered v k
  rw [u,w] at m
  exact ⟨_,restrict b hi m⟩

end Reduction
end Assemble
#print axioms Assemble.Reduction.classes
