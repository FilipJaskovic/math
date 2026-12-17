import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Systems

/-! Execute one requirement. Copy insertions carry every earlier
request. Overlap tables are tested in the system as it stands now. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open Heights HorizontalSuffix
variable {M : Type 1} [Capacity M]
variable {A B C D : Stage M}

attribute [local instance] Request.plan Request.stage

def enlarge (A : Stage M) {P T : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T]
    (u : Pass A.P P) (size : Size M T ∧ Size M P) (w : T → Weight) (v : Sound w) :
    Stage M where
  T := T
  P := P
  lowBound := size.1
  highBound := size.2
  weight := w
  valid := v
  E := u.high.run A.E
  full := by rw [u.active,u.upper,A.full]
  proper := by
    intro k
    rw [u.upper] at k
    exact A.proper (u.low.inj (k.trans u.unit.symm))

namespace Task

theorem insert (d : Request A.P A.T) :
    ∃ (B : Stage M) (u : Link A B), u.Logged ∧ run u (.inl d) := by
  obtain ⟨v,h,l⟩ := Heights.Probe.extension A.valid d
  letI : Joins d.path.Carrier := ⟨fun {_ _} a => Element.extension a⟩
  let B := enlarge A d.out (probed A.lowBound A.highBound d) v h
  let u : Link A B := ⟨d.out,l,fun z => d.carry z,rfl⟩
  exact ⟨B,u,⟨HorizontalSuffix.Probe.change d.path,rfl⟩,d.repeatable⟩

theorem rest (A : Stage M) : ∃ (B : Stage M) (u : Link A B), u.Logged :=
  let ⟨B,u,c,_⟩ := insert (A:=A) (extra A)
  ⟨B,u,c⟩

theorem short {L : Type _} (s : Size Nat L) : Thin (fun _ : L => True) := by
  classical
  obtain ⟨f,h⟩ := s
  refine ⟨fun n => if t : ∃ x, f x = n then some (Classical.choose t) else none,?_⟩
  intro x _
  have l : ∃ y, f y = f x := ⟨x,rfl⟩
  exact ⟨f x,by simp only [dif_pos l,h (Classical.choose_spec l)]⟩

theorem combine {L : Type 1} (s : Size Nat L) (t : List L) (r : ∀ x, x ∈ t)
    (d : Pattern L A.P A.T) :
    ∃ (B : Stage M) (u : Link A B), u.Logged ∧
      (d.Valid → Nonempty (d.send u.use).Solution) := by
  by_cases e : d.Valid
  · obtain ⟨z,f⟩ := e
    obtain ⟨w,a,b⟩ := Heights.Attachment.extension z t r A.valid
    let B := enlarge A z.out (merged A.lowBound A.highBound (Size.nat.under s) z) w a
    let u : Link A B := ⟨z.out,b,fun l => z.carry l,rfl⟩
    exact ⟨B,u,⟨HorizontalSuffix.Merger.change z.parent (short s),rfl⟩,fun _ => ⟨f.create⟩⟩
  obtain ⟨B,u,c⟩ := rest A
  exact ⟨B,u,c,fun h => False.elim (e h)⟩

theorem perform (d : Task A) : ∃ (B : Stage M) (u : Link A B), u.Logged ∧ run u d := by
  rcases d with d|d|d|⟨n,d⟩
  · exact insert (A:=A) d
  · exact combine (A:=A) oneBit [.lo,.hi] (by rintro (_|_) <;> simp) d
  · exact combine (A:=A) trit [none,some .lo,some .hi] (by rintro (_|(_|_)) <;> simp) d
  · exact combine (A:=A) (digits n) ((List.finRange n).map ULift.up)
      (fun i => List.mem_map.mpr ⟨i.down,List.mem_finRange i.down,rfl⟩) d

end Task
end Construction
end
end DiagramStage

#print axioms DiagramStage.Construction.Task.perform
