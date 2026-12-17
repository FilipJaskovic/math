import FJ.SetTheory.PartitionPrinciple.OneSort.Paths

/-! Charts and support codes on full diagrams. No labels are lost on
passing to the horizontal window. -/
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
open Ground


theorem matchTile [Capacity M] (s t : D R) : ∃ h : R.G, h.val • s.tile = t.tile := by
  obtain ⟨_,k⟩ := Tile.relabel S.room (s:=s.tile) (t:=t.tile) (s.full.trans t.full.symm)
  obtain ⟨h,v,e⟩ := R.req.2.1 _ s.saved.ok _ t.saved.ok ⟨_,k⟩
  exact ⟨⟨h,v⟩,e⟩

variable [Capacity M]
def fixing (q : D R) : Ground.Fixing (ground R) q (H q) where
  perm := PartGroup.Elem.val
  fix := fun a => a.ok
  acts _ _ := rfl
  index _ _ := rfl

def positions (q : D R) : Positions (ground R) q (H q) M where
  fix := fixing q
  cap := intersections q
  pos _ _ h := Classical.choose S.slotSize (Classical.choose h)
  inj r _ _ h k e := by
    have x := Classical.choose_spec S.slotSize e
    have u := Classical.choose_spec h
    rw [x] at u
    exact eqI (r.val.tile.single u (Classical.choose_spec k))
  move a r i k h := by
    apply congrArg (Classical.choose S.slotSize)
    exact (a • r).val.tile.faithful (Classical.choose_spec k)
      ((Tile.moved a.val.val r.val.tile _ _).mpr (Classical.choose_spec h))

def chart (R : Setup.Suborder.Frame S) : Chart (ground R) all S.slots S.D.A.P where
  slot t _ v := R.lift (t.tile.slot t.full v) (inside t.saved (t.tile.idx_mem (Tile.freeSlot t.full v)))
  inj t _ := fun x y e => Tile.idx_inj (h:=Tile.freeSlot t.full x)
    (k:=Tile.freeSlot t.full y) (congrArg R.forget e)
  inside t _ v := t.tile.idx_mem (Tile.freeSlot t.full v)
  fills t _ i u := by
    obtain ⟨x,h⟩ := u
    exact ⟨x,eqI (Tile.idx_eq h (Tile.freeSlot t.full x))⟩
  aligned s t _ _ := by
    obtain ⟨g,k⟩ := matchTile s t
    refine ⟨g,fun x => eqI ?_⟩
    have a := (Tile.moved g.val s.tile x _).mpr (s.tile.placed (Tile.freeSlot s.full x))
    change Tile.move g.val s.tile = _ at k
    rw [k] at a
    exact (Tile.idx_eq a (Tile.freeSlot t.full x)).symm
  unique s t _ _ g h := D.ext (eqD (Tile.uniqueFull s.tile t.tile s.full t.full g.val
    fun v => congrArg R.forget (h v)))
  tag _ _ h _ := Classical.choose h
  common := by
    intro r s t a b _ _ e z u
    have p : r.tile.Along s.tile (Classical.choose a) := Classical.choose_spec a
    have l : r.tile.Along t.tile (Classical.choose b) := Classical.choose_spec b
    rw [←e] at l
    exact eqI (Tile.commonSlot p l s.full t.full u)

theorem natural (R : Setup.Suborder.Frame S) : (chart R).Natural where
  all _ _ _ := trivial
  slots := by
    intro g d h k v
    exact eqI (Tile.idx_eq ((Tile.moved g.val d.tile v _).mpr
      (d.tile.placed (Tile.freeSlot d.full v))) (Tile.freeSlot (g • d).full v)).symm
  tags := by
    intro g d t l _ _
    have f : d.tile.Along t.tile (Classical.choose l) := Classical.choose_spec l
    exact (Tile.carryMove f g.val).exclusive (Classical.choose_spec (OrderedAction.mono g l))

def window (q : D R) : Ground.Window (ground R) q (H q) where
  part := id
  below _ := Order.rfl
  route e := ⟨e,fun _ h _ => h⟩
  moved _ _ := rfl

def parents (q : D R) : Parents (window q) where
  parent i := i.1 = true
  retained _ _ h _ := h
  moves g i := by
    change (g.val • i).1 = true ↔ i.1 = true
    rw [sortI]

end Construction.Plain
end
end DiagramStage
