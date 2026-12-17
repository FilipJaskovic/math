import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Attachment
import FJ.SetTheory.PartitionPrinciple.Forcing.Records

/-!
The actual two sorts of the diagram order. A condition has a type a,
a label index at every horizontal position and a label index at every
child position with active root above a. The letter P in this file
denotes positions in the full diagram, not the forcing poset.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]

namespace Point

def color : T ⊕ P → Bool
  | .inl _ => true
  | .inr _ => false

def openAt (a : T) : T ⊕ P → Prop
  | .inl _ => True
  | .inr p => a ≤ root p

def shift (f : P) : T ⊕ P → T ⊕ P
  | .inl x => .inl (endpt f*x)
  | .inr p => .inr (f*p)

def beyond (f : P) : T ⊕ P → Prop
  | .inl x => endpt f ≤ x
  | .inr p => f ≤ p

variable {a : T} {p q f k : P} {x y : T ⊕ P}

theorem openOne (x : T ⊕ P) : openAt 1 x := by
  cases x with
  | inl _ => exact True.intro
  | inr _ => exact HorizontalProbe.initial _

theorem shiftColor (f : P) (x : T ⊕ P) : color (shift f x) = color x := by cases x <;> rfl

theorem shiftId (h : endpt f = 1) (u : openAt (source f) x) : shift f x = x := by
  cases x with
  | inl x => simp only [shift,h,Monoid.oneMul]
  | inr p => exact congrArg Sum.inr (System.leftUnit h (System.fitsIff.mpr u))

theorem shiftInj (hx : openAt (source f) x) (hy : openAt (source f) y)
    (e : shift f x = shift f y) : x = y := by
  cases x <;> cases y <;> simp only [shift,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at e
  · exact congrArg Sum.inl (Monoid.cancel e)
  · exact congrArg Sum.inr
      (System.cancel (System.fitsIff.mpr hx) (System.fitsIff.mpr hy) e)

theorem shiftOpen (h : a ≤ root f) (v : openAt (source f) x) : openAt a (shift f x) := by
  cases x with
  | inl => trivial
  | inr => exact trans h (System.active (System.extend (System.fitsIff.mpr v)))

theorem range (v : openAt (source f) x) : beyond f (shift f x) := by
  cases x with
  | inl => exact HorizontalProbe.append _ _
  | inr => exact System.extend (System.fitsIff.mpr v)

theorem obtains (h : beyond f x) :
    ∃ y, openAt (source f) y ∧ shift f y = x := by
  cases x with
  | inl x =>
    obtain ⟨z,rfl⟩ := Monoid.leIff.mp h
    exact ⟨.inl z,True.intro,rfl⟩
  | inr p =>
    obtain ⟨q,k,rfl⟩ := System.divide h
    exact ⟨.inr q,System.fitsIff.mp k,rfl⟩

theorem consecutive (h : fits f p) (k : openAt (source p) x) :
    shift f (shift p x) = shift (f*p) x := by
  cases x with
  | inl x => simp only [shift,System.mulEnd h,Monoid.assoc]
  | inr q =>
    have z : fits p q := System.fitsIff.mpr k
    exact congrArg Sum.inr (System.assoc h z (System.longFits h z)).2.symm

theorem least (a : Join f p q) (b : Join (endpt f) (endpt p) (endpt q))
    (u : beyond f x) (v : beyond p x) : beyond q x := by
  cases x with
  | inl => exact b.least u v
  | inr => exact a.least u v

end Point

structure Tile (P T I : Type 1) [Monoid T] [Order P] [Mul P] [System P T]
    (kind : I → Bool) where
  level : T
  puts : T ⊕ P → I → Prop
  positions : ∀ x, Point.openAt level x ↔ ∃ i, puts x i
  typed : ∀ {x i}, puts x i → kind i = Point.color x
  single : ∀ {x i j}, puts x i → puts x j → i = j
  faithful : ∀ {x y i}, puts x i → puts y i → x = y

namespace Tile
open Point
variable {kind : I → Bool} {d r s t : Tile P T I kind} {i j : I} {f p g : P}
  {x y : T ⊕ P}

def contains (d : Tile P T I kind) (i : I) := ∃ x, d.puts x i

theorem allowed (e : d.puts x i) : openAt d.level x :=
  (d.positions x).mpr ⟨i,e⟩

theorem determined (h : s.level = t.level) (e : ∀ x i, s.puts x i → t.puts x i) :
    s = t := by
  have b : s.puts = t.puts := by
    apply funext
    intro x
    apply funext
    intro i
    apply propext
    refine ⟨e _ _,fun u => ?_⟩
    have z : openAt s.level x := h.symm ▸ allowed u
    obtain ⟨j,v⟩ := (s.positions _).mp z
    exact t.single (e _ _ v) u ▸ v
  cases s; cases t; simp_all only

/-- d contains a copy of s along f. -/
structure Along (s d : Tile P T I kind) (f : P) : Prop where
  into : d.level ≤ root f
  fromLevel : source f = s.level
  carry : ∀ {x i}, s.puts x i → d.puts (shift f x) i

theorem Along.allowedAt (a : s.Along d f) (h : s.puts x i) : openAt (source f) x :=
  a.fromLevel.symm ▸ allowed h

theorem Along.mono (a : s.Along d f) (h : s.contains i) : d.contains i :=
  let ⟨_,e⟩ := h
  ⟨_,a.carry e⟩

theorem Along.onImage (a : s.Along d f) (h : d.puts x i) :
    s.contains i ↔ beyond f x := by
  constructor
  · rintro ⟨y,e⟩
    rw [← d.faithful (a.carry e) h]
    exact range (a.allowedAt e)
  · intro u
    obtain ⟨y,v,rfl⟩ := obtains u
    rw [a.fromLevel] at v
    obtain ⟨j,w⟩ := (s.positions _).mp v
    exact ⟨y,d.single (a.carry w) h ▸ w⟩

theorem Along.through (a : s.Along d f) (b : r.Along s p) : r.Along d (f*p) := by
  have k : fits f p := System.fitsIff.mpr (a.fromLevel.symm ▸ b.into)
  refine ⟨trans a.into (System.active (System.extend k)),
    (System.prodSource k).trans b.fromLevel,?_⟩
  intro x i e
  rw [← consecutive k (b.allowedAt e)]
  exact a.carry (b.carry e)

theorem verticalSource {b : T} (h : endpt f = 1) (k : root f = b) :
    source f = b := by
  have z := System.sourceEq f
  rwa [h,Monoid.oneMul,k] at z

theorem unitAlong (d : Tile P T I kind) {f : P} (h : endpt f = 1)
    (k : root f = d.level) : d.Along d f := by
  refine ⟨leOfEq k.symm,verticalSource h k,?_⟩
  intro x i u
  rw [shiftId h ((verticalSource h k).symm ▸ allowed u)]
  exact u

theorem Along.exclusive (a : s.Along d f) (b : s.Along d p) : f = p := by
  obtain ⟨w,l,m⟩ := System.idAt (P := P) s.level
  obtain ⟨i,u⟩ := (s.positions (.inr w)).mp (leOfEq m.symm)
  have h : f*w = p*w := Sum.inr.inj (d.faithful (a.carry u) (b.carry u))
  rwa [System.rightUnit l (m.trans a.fromLevel.symm),
       System.rightUnit l (m.trans b.fromLevel.symm)] at h

theorem Along.sameSource (a : s.Along d f) (b : r.Along d f) : s = r := by
  refine determined (a.fromLevel.symm.trans b.fromLevel) ?_
  intro x i u
  obtain ⟨j,v⟩ := (r.positions x).mp (b.fromLevel ▸ a.allowedAt u)
  exact d.single (b.carry v) (a.carry u) ▸ v

theorem Along.reverse (a : s.Along d f) (b : d.Along s p) : s = d := by
  obtain ⟨w,l,m⟩ := System.idAt (P := P) d.level
  have e := (a.through b).exclusive (unitAlong _ l m)
  have fit : fits f p := System.fitsIff.mpr (a.fromLevel.symm ▸ b.into)
  have u := System.hor (System.extend fit)
  rw [e,l] at u
  have k : endpt f = 1 := Order.antisymm u (HorizontalProbe.initial _)
  have z := System.active (System.extend fit)
  rw [e,m] at z
  exact a.sameSource (unitAlong _ k (Order.antisymm z a.into))

instance : Order (Tile P T I kind) where
  le s d := ∃ f, s.Along d f
  rfl := by
    intro d
    obtain ⟨w,l,m⟩ := System.idAt (P := P) d.level
    exact ⟨w,unitAlong _ l m⟩
  trans a b :=
    let ⟨_,m⟩ := a
    let ⟨_,n⟩ := b
    ⟨_,n.through m⟩
  antisymm a b :=
    let ⟨_,m⟩ := a
    let ⟨_,n⟩ := b
    m.reverse n

theorem Along.below (a : s.Along d f) : s ≤ d := ⟨f,a⟩

def sites (P T : Type 1) [Monoid T] [Order P] [Mul P] [System P T]
    (kind : I → Bool) : Sites (Tile P T I kind) I where
  has := contains
  mono := by
    rintro _ _ ⟨_,h⟩
    exact h.mono

def sub (d : Tile P T I kind) {f : P} (k : d.level ≤ root f) : Tile P T I kind where
  level := source f
  puts x i := openAt (source f) x ∧ d.puts (shift f x) i
  positions x := by
    constructor
    · intro h
      obtain ⟨i,l⟩ := (d.positions _).mp (shiftOpen k h)
      exact ⟨i,h,l⟩
    · rintro ⟨i,h,_⟩; exact h
  typed e := (d.typed e.2).trans (shiftColor _ _)
  single u v := d.single u.2 v.2
  faithful u v := shiftInj u.1 v.1 (d.faithful u.2 v.2)

theorem subAlong (d : Tile P T I kind) {f : P} (k : d.level ≤ root f) :
    (d.sub k).Along d f := ⟨k,rfl,fun h => h.2⟩

theorem Along.factors (a : s.Along d f) (b : r.Along d p) :
    f ≤ p ↔ r ≤ s := by
  constructor
  · intro u
    obtain ⟨g,h,rfl⟩ := System.divide u
    have k : s.level ≤ root g := a.fromLevel ▸ System.fitsIff.mp h
    have e := b.sameSource (a.through (s.subAlong k))
    exact e.symm ▸ (s.subAlong k).below
  · rintro ⟨w,h⟩
    rw [b.exclusive (a.through h)]
    exact System.extend (System.fitsIff.mpr (a.fromLevel.symm ▸ h.into))

theorem Along.inter (a : s.Along d f) (b : r.Along d p) (left : f ≤ g)
    (right : p ≤ g) : ∃ v, v.Along d g ∧ v ≤ s ∧ v ≤ r := by
  have k := trans a.into (System.active left)
  exact ⟨_,d.subAlong k,(a.factors (d.subAlong k)).mp left,
    (b.factors (d.subAlong k)).mp right⟩

theorem meeting (sd : s ≤ d) (rd : r ≤ d) (ts : t ≤ s) (tr : t ≤ r) :
    ∃ v, t ≤ v ∧ v ≤ s ∧ v ≤ r ∧ (sites P T kind).Separated v s r := by
  obtain ⟨f,a⟩ := sd
  obtain ⟨p,b⟩ := rd
  obtain ⟨u,c⟩ := trans ts a.below
  have uf := (a.factors c).mpr ts
  have up := (b.factors c).mpr tr
  obtain ⟨g,h,l⟩ := System.joins ⟨u,uf,up⟩
  obtain ⟨v,e,vs,vr⟩ := a.inter b h.left h.right
  refine ⟨v,(e.factors c).mp (h.least uf up),vs,vr,?_⟩
  intro i m n
  obtain ⟨x,k⟩ := a.mono m
  exact (e.onImage k).mpr (Point.least h l ((a.onImage k).mp m) ((b.onImage k).mp n))

end Tile
end
end DiagramForcing

#print axioms DiagramForcing.Tile.meeting
#print axioms DiagramForcing.Tile.Along.exclusive
