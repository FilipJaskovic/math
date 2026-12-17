import FJ.SetTheory.PartitionPrinciple.OneSort.Tests

/-! Restrict the language to the original words before choosing a diagram filter. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
open Setup.Suborder.Frame
open Setup.Suborder
variable [ArraySize] [ClosedRows ArraySize.K] {N : Type 1} {S : Setup ArraySize.K N OneSort} {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}

open Ground Ground.Arrays
namespace Compare
variable {m : Tests R} (s : Compare m)

open LocalClasses.Language
def result (F : Sheet R.I) (L : Speech s.q) :=
  LowCases L (R.board.has s.a.dia) (inParents s.sets)
    (atFirst s.main (fun b => (s.bits b).Read F))

def describes (F : Sheet R.I) (L : Speech s.q) :=
  (∀ i, L.row i = (some i,[])) ∧
  (∀ r w i, L.read r w i ↔ Sees F r.val (decode m w i)) ∧
  (∀ r i, L.domain r i ↔ R.board.has r.val i ∧ L.read r (none,[]) i)

theorem realize {F : Sheet R.I} (l : s.a.Live F)
    (gen : ∀ P, s.binary P → ∃ c, c.Read F ∧ P c) :
    ∃ L, s.describes F L ∧ s.result F L := by
  obtain ⟨v,z,h⟩ := s.passed l gen
  let T := s.list.language s.sets.wide v z
  let L := T.limit (decode m) (fun i => (some i,[])) (fun _ => rfl)
  refine ⟨L,⟨fun _ => rfl,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,?_⟩
  rcases h with e|⟨a,b⟩
  · exact .inl e
  exact .inr ⟨⟨fun r w u => a.appears r (decode m w) u,
    fun k => a.names k,fun x y p q => a.compare x y p q⟩,b⟩

theorem dialogue [SmallFrame R] :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∃ L : Speech s.q, s.result e.F L ∧ Meaning m L e) := by
  let ok (F : Sheet R.I) (L : Speech s.q) := s.describes F L ∧ s.result F L
  let chosen (F : Sheet R.I) : Speech s.q := by
    classical
    exact if t : ∃ L, ok F L then Classical.choose t else Speech.empty _
  have g := Certified.met s.bound (fun _ u d =>
    s.rules.flatDense (R:=s.list) u d d (Bits.Extends.self _))
  apply (g.realize.and (Speech.listen chosen)).map
  rintro e ⟨k,r⟩ d
  have t : ∃ L, ok e.F L := s.realize d.1 k
  have a : ok e.F (chosen e.F) := by
    unfold chosen
    rw [dif_pos t]
    exact Classical.choose_spec t
  obtain ⟨⟨i,b,u⟩,w⟩ := a
  refine ⟨_,w,d.2,r,i,?_,?_,?_,?_⟩
  · intro a t w i l h v
    exact (b ..).mpr (Sees.up (show Sees e.F a.dia (decode m w i) from ⟨a,rfl,h,v⟩) l)
  · exact fun {_ _ _} h => (b ..).mp h
  · exact fun {_ _} h => ((u ..).mp h).2
  exact fun {_ _} h l => (u ..).mpr ⟨h,l⟩

end Compare

end Construction.Plain
end
end DiagramStage
