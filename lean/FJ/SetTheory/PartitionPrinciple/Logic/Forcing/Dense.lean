import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.MarkedEvents
import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.PureTruth
import FJ.SetTheory.PartitionPrinciple.Models.SeparationZF
import FJ.SetTheory.PartitionPrinciple.Logic.ProofRules

/-! Dense validity of a sentence in the full stock of symmetric names.
The test used to establish density may depend on the sentence. -/

namespace ChoiceProofs.Logic.Forcing
open CountableGround Event DiagramStage.Construction DiagramForcing LocalClasses
open SymmetricTree Tree Name Shelf
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I P C : Type 1} [Order D] [Order P]

variable (L : Stage D I P C) (S : Shelf C) {s : Sentence}

def Says (s : Sentence) (p : P) := (S.query s.translate).force L.basis Fin.elim0 p

def Valid (s : Sentence) := Event.dense (Says L S s)

def readIn (e : State D I) (s : Sentence) :=
  s.translate.eval (Fin.elim0 : Fin 0 → L.Model S e)

def Tests (s : Sentence) := Possible (fun e : State D I =>
  Closure.Bound Nat (Subtype e.act) → readIn L S e s)

theorem truth {e} (a : Stage.Calm L S e) (s : Sentence) :
    L.finds e (Says L S s) ↔ readIn L S e s := by
  let l : Stage.selected e (Fin.elim0 : Fin 0 → S.Old) := fun i => Fin.elim0 i
  have h := (Stage.pureTruth a s.translate).2 _ l
  rw [show L.present l = Fin.elim0 from funext fun i => Fin.elim0 i] at h
  exact h

theorem tests (h : Valid L S s) : Tests L S s := by
  apply ((L.meet _ h).and (L.calm S)).map
  rintro e ⟨⟨p,_,u,t⟩,a⟩ _
  exact (truth _ _ a _).mp ⟨p,u,t⟩

theorem consistent {T : Theory} (u : Nonempty P)
    (h : ∀ s, Proves T s → Valid L S s) : Consistent T := by
  rintro ⟨s,t,r⟩
  obtain ⟨p,_,c⟩ := h _ r (Classical.choice u)
  obtain ⟨q,w,d⟩ := h _ t p
  exact c q w d

open ProductName DiagramSelection
variable {G : Type 1} [Group G] [Action G I] [Action G D] [OrderedAction G D]
  {J : Ground D I G} {full : D → Prop}
  (w : J.Wide ArraySize.K full) (S : Shelf (Guard D I))

theorem valid (k : Tests (markedStage w) S s) : Valid (markedStage w) S s := by
  intro p
  let L := markedStage w
  obtain ⟨e,b,f,d,m,h⟩ := Possible.through p.bits p.dia (k.and (L.calm S))
  have seen : (L.filter e).seen p := ⟨f,Event.old d⟩
  obtain ⟨q,c,g⟩ := (truth L S h s).mpr (m b)
  obtain ⟨r,_,z,y⟩ := (L.filter e).common _ _ seen c
  exact ⟨r,z,(S.query s.translate).up y g⟩

end
end ChoiceProofs.Logic.Forcing
