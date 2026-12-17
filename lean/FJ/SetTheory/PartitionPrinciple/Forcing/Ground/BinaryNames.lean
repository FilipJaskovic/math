import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinarySize

/-! A name for a partial function with values in a ground set is tested
only on ground inputs. Incompatibility of distinct decisions gives a
ground bound for the whole set of possible values on a small domain. -/
namespace DiagramForcing.Bits
open DiagramStage.Construction
noncomputable section
variable {I κ M Y : Type 1} {X : Type _} [Capacity M]

def Functional (R : X → Y → Bits I κ → Prop) :=
  ∀ {x y z c d}, R x y c → R x z d → c.Agree d → y = z

def Can (R : X → Y → Bits I κ → Prop) (x : X) (y : Y) := ∃ c, R x y c

def Values (R : X → Y → Bits I κ → Prop) (y : Y) := ∃ x, Can R x y

variable {R : X → Y → Bits I κ → Prop}

theorem Functional.one (a : Functional R) (m : Size M κ) (x : X) :
    Size M (Subtype (Can R x)) := by
  let f (y : Subtype (Can R x)) := Classical.choose y.property
  have k (y : Subtype (Can R x)) : R x y.val (f y) := Classical.choose_spec y.property
  let A (d : Bits I κ) := ∃ y, f y = d
  have anti : Antichain A := by
    rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩ g
    exact congrArg f (Subtype.ext (a (k y) (k z) g))
  refine (chainBound _ anti m).via (fun y => ⟨f y,y,rfl⟩) ?_
  intro y z h
  have e : f y = f z := congrArg Subtype.val h
  apply Subtype.ext
  apply a (k y) (k z)
  rw [e]
  exact (f z).clear

theorem Functional.bound (a : Functional R) (m : Size M κ) (h : Size M X) :
    Size M (Subtype (Values R)) :=
  Size.unionPred h (a.one m)

theorem Functional.omits {R : X → AboveSize M → Bits I κ → Prop}
    (a : Functional R) (m : Size M κ) (h : Size M X) :
    ∃ y, ¬ Values R y := by
  apply Classical.byContradiction
  intro bad
  have all (y) : Values R y := Classical.byContradiction (fun v => bad ⟨y,v⟩)
  exact AboveSize.tooLarge M
    ((a.bound m h).via (fun y => ⟨y,all y⟩) (fun _ _ e => congrArg Subtype.val e))

/-- A name on a proper initial segment of either of the two larger
ordinals cannot hit all ordinals. The missing value works for all
generics, even without assuming that the function name is total. -/
theorem Functional.preserves {b : AboveSize M}
    {R : Prior AboveSize.prior b → AboveSize M → Bits I κ → Prop}
    (a : Functional R) (w : Size M κ) : ∃ y, ¬ Values R y :=
  a.omits w (AboveSize.before b)

theorem preservesCodeSize {b : CodeSize}
    {R : Prior AboveSize.prior b → CodeSize → Bits I RowLength → Prop}
    (a : Functional R) : ∃ y, ¬ Values R y := a.preserves (Size.same _)

theorem preservesLabels {b : Labels}
    {R : Prior AboveSize.prior b → Labels → Bits I RowLength → Prop}
    (a : Functional R) : ∃ y, ¬ Values R y := a.preserves Ordinals.length


def Announces (F : I → κ → Bool) (R : X → Y → Bits I κ → Prop) (x : X) (y : Y) :=
  ∃ c, c.Read F ∧ R x y c

theorem Functional.countable {R : Nat → Y → Bits I κ → Prop}
    (a : Functional R) {c : Bits I κ} {F : I → κ → Bool}
    (h : ∀ n, c.Dense (fun d => ∃ y, R n y d))
    (up : ∀ {n y d e}, R n y d → d.Extends e → R n y e)
    (meets : Meets F c (Decides R)) (live : c.Read F) :
    ∃ f : Nat → Y, ∃ d, d.Read F ∧
      (∀ n, R n (f n) d) ∧ ∀ n y, Announces F R n y ↔ y = f n := by
  obtain ⟨d,l,f,k⟩ := meets live (simultaneous h up)
  refine ⟨f,d,l,k,?_⟩
  intro n y
  constructor
  · rintro ⟨e,t,b⟩
    apply a b (k n)
    intro i j v w u p
    exact (t i j v u).symm.trans (l i j w p)
  rintro rfl
  exact ⟨d,l,k n⟩

end
end DiagramForcing.Bits
