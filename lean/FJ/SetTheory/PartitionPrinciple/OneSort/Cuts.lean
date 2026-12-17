import FJ.SetTheory.PartitionPrinciple.OneSort.Order

/-! Intersections of full placements are full. Extending a vertex by upward
closure inserts the partial placements without changing any full tests. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
variable {M N κ : Type 1} [Index M] {S : Setup M N OneSort} {R : Setup.Suborder.Frame S}


theorem joinFull {P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    (d : Simple P) {a b c : P} (x : root a = endpt a) (y : root b = endpt b)
    (h : Join a b c) : root c = endpt c := by
  obtain ⟨w,f,g⟩ := d.full (endpt c)
  have t : a ≤ w := d.reflects (by rw [f]; exact System.hor h.left)
    (by rw [x,g]; exact System.hor h.left)
  have u : b ≤ w := d.reflects (by rw [f]; exact System.hor h.right)
    (by rw [y,g]; exact System.hor h.right)
  exact Order.antisymm (trans (System.active (h.least t u)) (leOfEq g)) (System.bound _)

theorem fullSource {P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T] {f : P}
    (e : root f = endpt f) : source f = 1 := by
  apply Monoid.cancel (x:=endpt f)
  rw [System.sourceEq,e,Monoid.mulOne]

variable {q : D R} {r s : Above q} {v w : Vertex (Above q)}

def up (r : Above q) : Above q.tile := ⟨r.val.tile,r.over⟩

theorem up_inj : Function.Injective (up (q:=q)) :=
  fun _ _ h => Above.ext (D.ext (eqD (congrArg Above.val h)))

def back (t : Above q.tile) (h : t ≤ up r) (u : t.val.Full) : Above q :=
  ⟨⟨⟨t.val,down r.val.saved h⟩,u⟩,t.over⟩

theorem intersections [Capacity M] (q : D R) : (ground R).Intersections q := by
  intro r s t e k
  obtain ⟨f,a⟩ := (show r.val.tile ≤ t.val.tile from e)
  obtain ⟨p,b⟩ := (show s.val.tile ≤ t.val.tile from k)
  obtain ⟨u,c⟩ := (up t).over
  have uf := (a.factors c).mpr r.over
  have up' := (b.factors c).mpr s.over
  obtain ⟨g,h,l⟩ := System.joins ⟨u,uf,up'⟩
  obtain ⟨d,j,z,y⟩ := a.inter b h.left h.right
  have full := j.fromLevel.symm.trans (fullSource (joinFull S.D.checks.basic
    (Tile.fromFull r.val.full a) (Tile.fromFull s.val.full b) h))
  let x : Above q.tile := ⟨d,(j.factors c).mp (h.least uf up')⟩
  refine ⟨back x (r:=r) z full,z,y,?_⟩
  intro i m n
  obtain ⟨w,o⟩ := a.mono m
  exact (j.onImage o).mpr (Point.least h l ((a.onImage o).mp m) ((b.onImage o).mp n))

def extend (v : Vertex (Above q)) : Vertex (Above q.tile) where
  root := up v.root
  has t := t ≤ up v.root ∧ ∃ r, v.has r ∧ up r ≤ t
  top := ⟨Order.rfl,_,v.top,Order.rfl⟩
  inside h := h.1
  up := by
    rintro _ t ⟨_,s,e,l⟩ u h
    exact ⟨h,s,e,trans l u⟩
  pair := by
    rintro _ _ ⟨_,s,a,h⟩ ⟨_,r,b,e⟩
    obtain ⟨t,k,g,l⟩ := v.pair a b
    exact ⟨up t,⟨v.inside k,t,k,Order.rfl⟩,trans (show up t ≤ up s from g) h,
      trans (show up t ≤ up r from l) e⟩

theorem hasUp : (extend v).has (up r) ↔ v.has r := by
  constructor
  · rintro ⟨h,s,e,k⟩
    exact v.up e k h
  exact fun h => ⟨v.inside h,_,h,Order.rfl⟩

theorem extend_inj : Function.Injective (extend (q:=q)) := by
  intro v w h
  apply Vertex.ext (up_inj (congrArg Vertex.root h))
  intro t
  rw [← hasUp,← hasUp (v:=w),h]

theorem onUp (h : v.On w) : (extend v).On (extend w) := by
  refine ⟨h.below,fun x => ?_⟩
  constructor
  · rintro ⟨a,s,u,b⟩
    exact ⟨⟨trans a (show up v.root ≤ up w.root from h.below),s,((h.exact _).mp u).1,b⟩,a⟩
  rintro ⟨⟨_,s,e,l⟩,b⟩
  exact ⟨b,s,(h.exact s).mpr ⟨e,show up s ≤ up v.root from trans l b⟩,l⟩

theorem linkUp (h : v.Link w) : (extend v).Link (extend w) :=
  let ⟨t,a,b⟩ := h
  ⟨extend t,onUp a,onUp b⟩

theorem countVertices [SmallFrame R] [Capacity M] (q : D R) : Size M (Vertex (Above q)) := by
  open Setup.Suborder in
  apply (R.sizeD.pair (fun t => here q.tile t.val)).via
    (fun v => ⟨v.root.val.saved,extend v,rfl⟩)
  intro v w h
  have e := congrArg
    (fun z : (Σ t : R.D, Setup.Suborder.At q.tile t.val) => z.2.val) h
  exact extend_inj e

end Construction.Plain
end
end DiagramStage
