import FJ.SetTheory.PartitionPrinciple.OneSort.Requests
import FJ.SetTheory.PartitionPrinciple.Forcing.Gap

/-! Only the first of the two nontrivial alternatives is possible for these
data. Every label outside the base can be copied at every vertex. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
variable {M N κ : Type 1} [Index M] [Capacity M] {S : Setup M N OneSort} {R : Setup.Suborder.Frame S}
open Ground


variable {p q t : D R}

def fresh (p t : D R) (i : R.I) :=
  p ≤ t ∧ (ground R).has t i ∧ ¬(ground R).has p i

theorem prepared (a : p.tile.Along q.tile S.D.A.E) :
    Prepared (ground R) p (M × M) (window q).flat (fresh p) := by
  rintro v _ t i ⟨⟨β,b⟩,m,n⟩
  have neq : p ≠ t := fun e => n (e.symm ▸ m)
  obtain ⟨_,⟨B⟩⟩ := repetitions ((Size.same M).prod (Size.same M)) v a (β:=β) b neq
  obtain ⟨C,u,h⟩ := copies B
  exact ⟨t,Order.rfl,C,m,n,u,h i m n⟩

omit [Capacity M] in
theorem extra (p : D R) : ∃ q : D R, p.tile.Along q.tile S.D.A.E := by
  obtain ⟨w,k,h⟩ := Setup.Suborder.Frame.next p.full
  exact ⟨⟨w,h⟩,k⟩

theorem freeLabel (a : p.tile.Along q.tile S.D.A.E) :
    ∃ i : R.I, (ground R).has q i ∧ ¬(ground R).has p i ∧ i.1 = true := by
  obtain ⟨_,j,e,l⟩ := Tile.freshEdge (p:=p.tile) (t:=q.tile) a q.full S.D.A.proper
  exact ⟨R.lift j (inside q.saved e.target),e.target,l,e.parent⟩

theorem spread (a : p.tile.Along q.tile S.D.A.E) : Spread (parents q) M := by
  constructor
  · intro v _
    obtain ⟨i,m,n,b⟩ := freeLabel a
    have neq : p ≠ q := fun e => n (e.symm ▸ m)
    obtain ⟨_,⟨B⟩⟩ := repetitions (Size.same M) v a a neq
    obtain ⟨C,_,h⟩ := copies B
    exact ⟨_,C.different (t:=Marked.bare (ground R) M q) m n,
      fun x => ⟨h i m n x,(sortI (C.perm x) i).trans b⟩⟩
  exact fun v e => False.elim (e v.top)

def center (q : D R) : Vertex (Above q) where
  root := ⟨q,Order.rfl⟩
  has t := t.val ≤ q
  top := Order.rfl
  inside h := h
  up _ _ h := h
  pair := fun {r s} _ _ => ⟨⟨q,Order.rfl⟩,Order.rfl,r.over,s.over⟩

theorem repeats (a : p.tile.Along q.tile S.D.A.E) :
    Repeats (ground R) M p q all := by
  rintro t _ ⟨β,b⟩ n
  obtain ⟨_,⟨B⟩⟩ := repetitions (Size.same M) (center q) a (β:=β) b n
  obtain ⟨C,u,_⟩ := copies B
  exact ⟨C,u⟩

abbrev payload (p q : D R) (κ : Type 1) :=
  Data (ground R) p q (H q) κ M S.slots S.D.A.P all

def data (a : p.tile.Along q.tile S.D.A.E) (w : Size M κ) : payload p q κ where
  over := a.below
  pos := positions q
  chart := chart R
  natural := natural R
  wide := letI := w.fitsRows; wide R
  pack := Classical.choose (S.rowSize w)
  inj := Classical.choose_spec (S.rowSize w)
  paths := paths q
  encoder := S.o.coder
  window := window q
  parents := parents q
  spread := spread a
  near := fresh p
  far := fun _ _ => False
  lower := (prepared a).choices
  upper := (show Prepared (ground R) p (M × M) (fun v => ¬ (window q).flat v)
    (fun _ _ => False) from fun _ _ _ _ h => False.elim h).choices
  above₁ := fun _ _ h => h.1
  above₂ := fun _ _ h => False.elim h
  retained := fun _ _ _ _ _ h n => n h
  classify := fun _ _ t _ m _ n => .inl ⟨trans a.below t,m,n⟩

end Construction.Plain
end
end DiagramStage
