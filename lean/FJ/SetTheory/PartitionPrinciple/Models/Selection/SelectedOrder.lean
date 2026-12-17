import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectionRequests

/-! A downward closed family of placements with its restricted
action. The retained permutations are distinguished on the
retained indices. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder


structure Frame (S : Setup M N spec) where
  a : Pick S
  base : Basic a
  req : Requests a

def frame [Capacity M] (S : Setup M N spec) : Frame S :=
  let h := chooseFrame S
  ⟨Classical.choose h,(Classical.choose_spec h).2.1,(Classical.choose_spec h).2.2⟩

/-- The entire diagram order, with every permutation of the two sorts. -/
def unrestricted [Capacity M] (S : Setup M N spec) : Frame S where
  a _ := True
  base := by
    obtain ⟨t,_⟩ := S.fill (fun _ _ => False) (by nofun) (by nofun) (by nofun)
    refine ⟨⟨t,trivial⟩,trivial,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,
      fun _ _ => trivial,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,
      fun _ _ _ _ => trivial,?_⟩
    intro g _ h _ k
    exact Classical.byContradiction fun n => k (Perm.ext (fun i =>
      Classical.byContradiction fun l => n ⟨i,trivial,l⟩))
  req := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rintro _ _ _ _ _ _ ⟨w,e⟩
      exact ⟨w,trivial,e⟩
    · rintro _ _ _ _ ⟨g,e⟩
      exact ⟨g,trivial,e⟩
    · intro t _ x _ y _ s _ r _ e
      obtain ⟨g,h⟩ := (Tile.indexSupply S.room).finite t x y s r e
      exact ⟨g,trivial,h⟩
    · rintro _ _ _ _ _ _ _ _ ⟨k,l⟩
      exact ⟨k,trivial,l⟩
    · intro t _ e
      obtain ⟨w,l⟩ := Tile.next S.fill t e S.unit S.spare
      exact ⟨w,trivial,l⟩
    intro t _ r _ J sj v _
    have z : Size M (ULift.{1} J) :=
      (show ShortDomain M J from ⟨J,sj,Size.same J⟩).fits.via ULift.down (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl)
    obtain ⟨w,g,f,k⟩ := S.extend t (coverSet S r z (fun j => v j.down))
    exact ⟨w,trivial,g,f,fun _ e => k _ (.inl e),fun j n => k _ (.inr ⟨j,⟨n⟩,rfl⟩)⟩

namespace Frame

class SmallFrame (R : Frame S) : Prop where
  bound : Size M (Subtype R.a)

instance [Capacity M] : SmallFrame (frame S) := ⟨(Classical.choose_spec (chooseFrame S)).1⟩

variable (R : Frame S)

abbrev Id := {x : N // R.a (.index x)}

structure D (R : Frame S) where
  val : S.conditions
  ok : saved R.a val

def perms : PartGroup (permutations N) where
  mem := uses R.a
  unit := R.base.2.1
  mul := fun x y => R.base.2.2.2.2.2.1 _ x _ y
  inv := fun x => R.base.2.2.2.2.1 _ x

abbrev G := R.perms.Elem
abbrev I := labels R.Id
def forget (i : R.I) : labels N := (i.1,i.2.val)
def lift (i : labels N) (h : knows R.a i) : R.I := (i.1,⟨i.2,h⟩)

variable {R}

theorem eqD {x y : R.D} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all only

theorem eqI {i j : R.I} (h : R.forget i = R.forget j) : i = j :=
  Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

instance : Order R.D where
  le s t := s.val ≤ t.val
  rfl := Order.rfl
  trans := Order.trans
  antisymm := fun h k => eqD (Order.antisymm h k)

instance : Action R.G R.D where
  smul g t := ⟨g.val • t.val,R.base.2.2.2.2.2.2.1 _ g.ok _ t.ok⟩
  ident t := eqD (Action.ident (G:=permutations N) t.val)
  compose g h t := eqD (Action.compose g.val h.val t.val)

instance : OrderedAction R.G R.D where
  mono g r t h := OrderedAction.mono g.val (show r.val ≤ t.val from h)

instance : Action R.G R.I where
  smul g i := R.lift (g.val • R.forget i) (R.base.2.2.2.2.2.2.2.1 _ g.ok _ i.2.property)
  ident i := eqI (Action.ident (G:=permutations N) (R.forget i))
  compose g h i := eqI (Action.compose g.val h.val (R.forget i))

theorem carriesD (g : R.G) (t : R.D) : (g • t).val = g.val • t.val := rfl
theorem carriesI (g : R.G) (i : R.I) : R.forget (g • i) = g.val • R.forget i := rfl
theorem sortI (g : R.G) (i : R.I) : (g • i).1 = i.1 := g.val.sort _

theorem faithful (g h : R.G) (e : ∀ i : R.I, g • i = h • i) : g = h := by
  apply PartGroup.Elem.ext
  apply Classical.byContradiction
  intro u
  obtain ⟨i,b,l⟩ := R.base.2.2.2.2.2.2.2.2 _ g.ok _ h.ok u
  exact l (congrArg R.forget (e (R.lift i b)))

theorem down (t : R.D) {r : S.conditions} (e : r ≤ t.val) : saved R.a r :=
  R.base.2.2.1 _ t.ok _ e

theorem inside (t : R.D) {i} (h : t.val.contains i) : knows R.a i :=
  R.base.2.2.2.1 _ t.ok _ h

variable (R)

theorem initial : Nonempty R.D := by
  obtain ⟨t,h⟩ := R.base.1
  exact ⟨⟨t,h⟩⟩

theorem sizeD [SmallFrame R] : Size M R.D :=
  (SmallFrame.bound (R:=R)).via (fun d => ⟨_,d.ok⟩)
    (fun _ _ e => eqD (Item.tile.inj (congrArg Subtype.val e)))

theorem sizeG [SmallFrame R] : Size M R.G :=
  (SmallFrame.bound (R:=R)).via (fun g => ⟨.perm g.val,g.ok⟩)
    (fun _ _ e => PartGroup.Elem.ext (Item.perm.inj (congrArg Subtype.val e)))

theorem sizeI [SmallFrame R] [Capacity M] : Size M R.I :=
  Size.bool.prod ((SmallFrame.bound (R:=R)).via (fun n => ⟨.index n.val,n.property⟩)
    (fun _ _ e => Subtype.ext (Item.index.inj (congrArg Subtype.val e))))

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
