import Std

/-!
From quotients of subsets of a seed to unrestricted reversal.
The only choice assumption is a parameter for the wellordered
index type. Injections here are graphs, so there is no global
choice of preimages hidden in a function-producing operation.
-/
namespace Assemble

variable {I B Z Y : Type 1}

def dom (r : B → Z → Prop) (b : B) := ∃ z, r b z
def ran (r : B → Z → Prop) (z : Z) := ∃ b, r b z
def single (r : B → Z → Prop) := ∀ {b z z'}, r b z → r b z' → z = z'

structure Injects (S : Z → Prop) (T : B → Prop) (j : Z → B → Prop) : Prop where
  defined : ∀ z, S z ↔ dom j z
  within : ∀ {z b}, j z b → T b
  function : single j
  unique : ∀ {z z' b}, j z b → j z' b → z = z'

/-- A partial function has a reverse injection of its range into
its domain. No compatibility with the original tags is required. -/
def Reverses (B : Type 1) :=
  ∀ (Z : Type 1) (r : B → Z → Prop), single r → ∃ j, Injects (ran r) (dom r) j

def image (S : Z → Prop) (f : Z → Y) (y : Y) : Prop := ∃ z, S z ∧ f z = y

theorem transfer (pp : Reverses B) (r : B → Z → Prop) (sr : single r) (f : Z → Y) :
    ∃ j, Injects (image (ran r) f) (ran r) j := by
  obtain ⟨p,hp⟩ := pp Z r sr
  let s := fun b y => ∃ z, p z b ∧ f z = y
  have hs : single s := by
    rintro b y y' ⟨z,h,rfl⟩ ⟨z',h',rfl⟩
    exact congrArg f (hp.unique h h')
  obtain ⟨q,hq⟩ := pp Y s hs
  let j := fun y z => ∃ b, q y b ∧ p z b
  refine ⟨j,?_,?_,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨b,hb⟩ := (hp.defined z).mp hz
      obtain ⟨c,hc⟩ := (hq.defined _).mp ⟨b,z,hb,rfl⟩
      obtain ⟨_,u,pu,_⟩ := hq.within hc
      exact ⟨u,c,hc,pu⟩
    · rintro ⟨z,b,hq',_⟩
      obtain ⟨c,u,pu,hu⟩ := (hq.defined y).mpr ⟨b,hq'⟩
      exact ⟨u,(hp.defined u).mpr ⟨c,pu⟩,hu⟩
  · rintro y z ⟨b,_,pb⟩
    exact (hp.defined z).mpr ⟨b,pb⟩
  · rintro y z z' ⟨b,h,k⟩ ⟨b',h',k'⟩
    cases hq.function h h'
    exact hp.unique k k'
  · rintro y y' z ⟨b,h,k⟩ ⟨b',h',k'⟩
    cases hp.function k k'
    exact hq.unique h h'

class WellOrdered (I : Type 1) extends LE I where
  antisymm : ∀ {i j : I}, i ≤ j → j ≤ i → i = j
  least : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → i ≤ j

def ChoiceOn (I : Type 1) :=
  ∀ (A : Type 1) (P : I → A → Prop), (∀ i, ∃ a, P i a) → ∃ g : I → A, ∀ i, P i (g i)

variable [WellOrdered I] (u : I → B → Z) (f : Z → Y)

def hits (y : Y) (i : I) := ∃ b, f (u i b) = y

def first (y : Y) (i : I) := hits u f y i ∧ ∀ j, hits u f y j → i ≤ j

theorem firstUnique {y : Y} {i j : I} (h : first u f y i) (k : first u f y j) : i = j :=
  WellOrdered.antisymm (h.2 _ k.1) (k.2 _ h.1)

def row (i : I) (b : B) (z : Z) := u i b = z ∧ first u f (f z) i

theorem rowSingle (i : I) : single (row u f i) :=
  fun h k => h.1.symm.trans k.1

theorem rowImage (i : I) (y : Y) :
    image (ran (row u f i)) f y ↔ first u f y i := by
  constructor
  · rintro ⟨_,⟨_,_,h⟩,rfl⟩
    exact h
  · intro h
    obtain ⟨b,e⟩ := h.1
    exact ⟨u i b,⟨b,rfl,e.symm ▸ h⟩,e⟩

theorem rowDisjoint {z : Z} {i j : I} (h : ran (row u f i) z) (k : ran (row u f j) z) :
    i = j :=
  firstUnique u f (y := f z) (let ⟨_,_,e⟩ := h; e) (let ⟨_,_,e⟩ := k; e)


/-- The tagged images need not be disjoint before the first-hit test. -/
theorem reverse (pp : Reverses B) (ac : ChoiceOn I)
    (onto : ∀ z, ∃ i b, u i b = z) (surj : ∀ y, ∃ z, f z = y) :
    ∃ j, Injects (fun _ : Y => True) (fun _ : Z => True) j := by
  let P := fun i => Injects (image (ran (row u f i)) f) (ran (row u f i))
  obtain ⟨g,hg⟩ := ac (Y → Z → Prop) P
    (fun i => transfer pp (row u f i) (rowSingle u f i) f)
  let j := fun y z => ∃ i, g i y z
  refine ⟨j,?_,fun _ => trivial,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := surj y
    obtain ⟨i,b,rfl⟩ := onto z
    obtain ⟨k,hk⟩ := WellOrdered.least (hits u f (f (u i b))) ⟨i,b,rfl⟩
    obtain ⟨w,h⟩ := ((hg k).defined _).mp ((rowImage u f _ _).mpr hk)
    exact ⟨fun _ => ⟨w,k,h⟩,fun _ => trivial⟩
  · rintro y z z' ⟨i,h⟩ ⟨k,h'⟩
    have hi := (rowImage u f i y).mp (((hg i).defined y).mpr ⟨z,h⟩)
    have hk := (rowImage u f k y).mp (((hg k).defined y).mpr ⟨z',h'⟩)
    cases firstUnique u f hi hk
    exact (hg i).function h h'
  · rintro y y' z ⟨i,h⟩ ⟨k,h'⟩
    cases rowDisjoint u f ((hg i).within h) ((hg k).within h')
    exact (hg i).unique h h'

end Assemble
#print axioms Assemble.transfer
#print axioms Assemble.reverse
