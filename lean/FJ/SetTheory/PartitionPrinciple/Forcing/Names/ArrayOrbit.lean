import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.TableNames

/-! An orbit as a set of arrays, with no distinguished generator.
The uniform formula for the first forcing can quantify over this
set. Any array in it determines exactly the same orbit. -/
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
variable {p : D}

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

def put (g : H) (x : I → κ → Bool) (i : I) := x (Inv.inv g • i)

theorem put_comp (g h : H) (x : I → κ → Bool) : put (g*h) x = put g (put h x) := by
  funext i
  unfold put
  apply congrArg x
  apply actInjective (g*h)
  rw [undoAct,Action.compose,undoAct,undoAct]

theorem put_one (x : I → κ → Bool) : put (1:H) x = x := Shift.rootRow

/-- Data in the first extension. All fields other than the underlying
set are propositions, including the tests used to form local quotients. -/
structure ArrayOrbit (Z : Data J p q H κ M V A full) (R : Rows J κ q)
    (a : Marked J κ) where
  inside : (I → κ → Bool) → Prop
  closed : ∀ g : H, ∀ x, inside x → inside (put g x)
  orbit : ∀ x y, inside x → inside y → ∃ g : H, put g x = y
  live : ∀ x, inside x → a.Live x
  tests : ∀ x, inside x → ∀ P, Trial Z R P → ∀ c : Bits I κ, c.Meets x P
  length : DiagramForcing.Ample κ κ
  many : DiagramForcing.Ample κ M

namespace ArrayOrbit

variable (o : ArrayOrbit Z R a)

abbrev Member := Subtype o.inside

instance : Action H o.Member where
  smul g x := ⟨_,o.closed g _ x.property⟩
  ident _ := Subtype.ext (put_one _)
  compose _ _ _ := Subtype.ext (put_comp ..)

def arrays : Arrays Z R a o.Member where
  bit u := u.val
  covariant := by
    intro g x i w
    change x.val (Inv.inv g • (g • i)) w = x.val i w
    rw [cancelAct]
  length := o.length
  many := o.many
  live x := o.live x.val x.property
  separates x i j _ := o.tests _ x.property _ (.apart i j) _
  resolves x _ h m := o.tests _ x.property _ (.member m h) _
  findNear x := o.tests _ x.property _ .near _
  findFar x := o.tests _ x.property _ .far _
  copyNear x v e m i u n := o.tests _ x.property _ (.low v e m i u n) _
  copyFar x v e m i u n := o.tests _ x.property _ (.high v e m i u n) _


theorem present (base : a.dia = p) (l : a.Live F) (generic : readsAll Z R F)
    (length : DiagramForcing.Ample κ κ)
    (many : DiagramForcing.Ample κ M) :
    ∃ o : ArrayOrbit Z R a, o.inside F := by
  let U := orbitArrays Z R base l generic length many
  refine ⟨{
    inside := fun x => ∃ g : H, put g F = x
    closed := ?_
    orbit := ?_
    live := ?_
    tests := ?_
    length := length
    many := many
  },1,put_one _⟩
  · rintro g _ ⟨h,rfl⟩
    exact ⟨g*h,put_comp ..⟩
  · rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h * Inv.inv g, by rw [← put_comp,Group.assoc,Group.left_inv,Group.right]⟩
  · rintro _ ⟨g,rfl⟩
    exact U.live ⟨g⟩
  rintro _ ⟨g,rfl⟩ _ h c
  exact seesAll Z R generic ⟨g⟩ c h

theorem unique (o' : ArrayOrbit Z R a) {x}
    (b : o.inside x) (b' : o'.inside x) : o = o' := by
  have eq : o.inside = o'.inside := by
    funext y
    apply propext
    constructor
    · intro z
      obtain ⟨g,rfl⟩ := o.orbit x y b z
      exact o'.closed g _ b'
    intro z
    obtain ⟨g,rfl⟩ := o'.orbit x y b' z
    exact o.closed g _ b
  cases o
  cases o'
  simp only at eq
  cases eq
  rfl

variable (Q : ∀ o : ArrayOrbit Z R a, o.Member → Prop)

/-- Predicate of the array alone. The rules defining Q are fixed
independently of the starting array. -/
def ask (x : I → κ → Bool) :=
  ∃ (o : ArrayOrbit Z R a) (u : o.Member), u.val = x ∧ Q o u

theorem same (u : o.Member) : ask Q u.val ↔ Q o u := by
  constructor
  · rintro ⟨o',v,e,t⟩
    have h := o.unique o' u.property (e ▸ v.property)
    subst o'
    exact (Subtype.ext e : v = u) ▸ t
  exact fun t => ⟨o,u,rfl,t⟩


variable {W Y : Type 1} (B : Basis H I κ)
  (Q' : ∀ o : ArrayOrbit Z R a, o.Member → Above q → W → Y → Prop)

/-- The two directions of the binary forcing theorem for ask, on
the given generic and its translates, for a ground list of clauses. -/
def truth (E : Clauses B.Below (Above q) W Y) :=
  ∀ F, o.inside F → ∀ r w y,
    ask (fun o u => Q' o u r w y) F ↔ ∃ b, b.val.Read F ∧ E b r w y

theorem read {S T : Display H o.Member (Above q) M}
    (c : Coding H o.Member (Above q) M) (X : Names S W) (L : Names T Y)
    (law : Q' o = c.phi X L) {E : Clauses B.Below (Above q) W Y}
    (t : o.truth B Q' E) :
    c.Reads X L (B.through o.arrays.sig.toReadout) E := by
  intro u r w y
  have h := t _ u.property r w y
  rw [o.same _ u] at h
  change Q' o u r w y ↔ _ at h
  rw [law] at h
  exact h

end ArrayOrbit
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.ArrayOrbit
#print axioms present
#print axioms same
#print axioms DiagramForcing.Ground.ArrayOrbit.read
