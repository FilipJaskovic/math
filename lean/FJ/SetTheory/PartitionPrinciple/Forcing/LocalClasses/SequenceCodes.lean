import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.VertexAction

/-! Coding an element by the eventual value of a sequence of local
records. The records can vary along the sequence. Their equality at
even one common contraction detects equality of elements at a vertex. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D G M Ω : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]


/-- Encode sequences up to eventual equality in the same cardinal. -/
structure Encoder (M : Type 1) where
  run : (Nat → Option M) → M
  separates : ∀ x y, run x = run y ↔ ∃ N, ∀ n ≥ N, x n = y n

/-- One sequence of diagrams for each component, up to eventual equality.
No monotonicity is needed here. -/
structure Routes (D : Type 1) [Order D] where
  atV : Vertex D → Nat → D
  inside : ∀ v : Vertex D, ∃ N, ∀ n ≥ N, v.has (atV v n)
  change : ∀ {v w : Vertex D}, v.Link w → ∃ N, ∀ n ≥ N, atV v n = atV w n

def Routes.moves (u v : Routes D) (g : G) :=
  ∀ a, ∃ N, ∀ n ≥ N, v.atV (g • a) n = g • u.atV a n

structure Reading (A : Family D) (M : Type 1) where
  code : ∀ {r}, A.atD r → M
  inj : ∀ r, Function.Injective (code (r:=r))

/-- An identifier is required to distinguish elements of the same exact
fibre. It must keep its value along every inclusion. -/
structure Ids (A : Family D) (M : Type 1) where
  run : ∀ {r}, A.atD r → M
  natural : ∀ {s r} (h : s ≤ r) (x : A.atD s), run (A.inc h x) = run x
  separates : ∀ {r} {x y : A.atD r}, A.support x = A.support y → run x = run y → x = y

variable {A B : Family D} {s r t : D}

namespace Reading
variable (d : Reading A M) (e : Encoder M) (u : Routes D)

def read (x : A.atD r) (s : D) : Option M := by
  classical
  exact if h : A.occurs x s then some (d.code (Classical.choose (Classical.choose_spec h)))
    else none

theorem known (x : A.atD s) (h : s ≤ r) : d.read (A.inc h x) s = some (d.code x) := by
  have p : A.occurs (A.inc h x) s := ⟨h,x,rfl⟩
  unfold read
  rw [dif_pos p,A.mono h (Classical.choose_spec (Classical.choose_spec p))]

def seq (x : A.atD r) (n : Nat) := d.read x (u.atV (A.support x) n)

theorem natural (k : s ≤ r) (x : A.atD s) :
    e.run (d.seq u (A.inc k x)) = e.run (d.seq u x) := by
  obtain ⟨N,t⟩ := u.change (A.inclusion k x).link
  obtain ⟨l,p⟩ := u.inside (A.support x)
  refine (e.separates _ _).mpr ⟨max N l,?_⟩
  intro n h
  obtain ⟨a,b⟩ := Nat.max_le.mp h
  let y := u.atV (A.support x) n
  obtain ⟨v,z,m⟩ := (show A.occurs x y from p n b)
  unfold seq
  rw [←t n a]
  change d.read (A.inc k x) y = d.read x y
  rw [←m,A.compose,d.known,d.known]

theorem injAt {x y : A.atD r} (p : A.support x = A.support y)
    (k : e.run (d.seq u x) = e.run (d.seq u y)) : x = y := by
  obtain ⟨N,a⟩ := (e.separates _ _).mp k
  obtain ⟨l,b⟩ := u.inside (A.support x)
  let n := max N l
  let z := u.atV (A.support x) n
  have f : (A.support x).has z := b n (Nat.le_max_right _ _)
  have g : (A.support y).has z := p ▸ f
  obtain ⟨v,q,i⟩ := (show A.occurs x z from f)
  obtain ⟨w,s,j⟩ := (show A.occurs y z from g)
  have r := a n (Nat.le_max_left _ _)
  unfold seq at r
  rw [←p] at r
  change d.read x z = d.read y z at r
  rw [←i,←j,d.known,d.known] at r
  exact i.symm.trans ((congrArg (A.inc v) (d.inj _ (Option.some.inj r))).trans j)

def ids : Ids A M where
  run x := e.run (d.seq u x)
  natural := d.natural e u
  separates := d.injAt e u


theorem covariant {v : Routes D} {g : G} (m : Rename g A B) (a : u.moves v g)
    (d' : Reading B M) (b : ∀ {s} (x : A.atD s), d'.code (m.atR x) = d.code x)
    (x : A.atD r) : (d'.ids e v).run (m.atR x) = (d.ids e u).run x := by
  obtain ⟨i,t⟩ := a (A.support x)
  obtain ⟨j,l⟩ := u.inside (A.support x)
  apply (e.separates _ _).mpr
  refine ⟨max i j,?_⟩
  intro n h
  obtain ⟨p,q⟩ := Nat.max_le.mp h
  let s := u.atV (A.support x) n
  obtain ⟨k,y,w⟩ := (show A.occurs x s from l n q)
  unfold seq
  rw [m.support,t n p]
  change d'.read (m.atR x) (g • s) = d.read x s
  rw [←w,←m.go,d'.known,d.known,b]

end Reading
end
end LocalClasses
#print axioms LocalClasses.Reading.ids
#print axioms LocalClasses.Reading.covariant
