import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Interval

/-! Every prescription is an internal graph. The same lower total and
the same multiplicity work in all four assertions of the spectrum theorem. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def spectrum (I F B H W C M c : Fin n) : Formula n :=
  .and (wellord M) (.and (copiesIn M H C) (.and (copies C B c)
    (.and (.all (.and
      ((realizes I.succ F.succ v0).iff (inInterval v0 C.succ B.succ M.succ))
      ((realizes I.succ F.succ v0).iff (listed v0 C.succ B.succ W.succ M.succ c.succ))))
    (.and (orderedTerms C B W M c) ((onlyOne I F).iff (smaller M c))))))

def bounds (I F B H W : Fin n) : Formula n :=
  .ex (.ex (.ex (.and (endpoints (up3 I) (up3 F) (up3 H) v2 v1)
    (spectrum (up3 I) (up3 F) (up3 B) (up3 H) (up3 W) v2 v1 v0))))

def allAssignments (B H W : Fin n) : Formula n :=
  .all (.all ((family v1 v0).imp (bounds v1 v0 (up2 B) (up2 H) (up2 W))))

variable [Base V]

theorem sat_spectrum {I F B H W C M c : Fin n} (h : Material.indexed (v I) (v F))
    (s : SumInterval (v B) (v H) (v W) (v I) (ev (v F)) (v C) (v M) (v c)) :
    Sat (spectrum I F B H W C M c) v := by
  simp only [spectrum,sat_and,sat_wellord,sat_copiesIn,sat_copies,sat_all,
    sat_iff,sat_interval,sat_listed,sat_orderedTerms,sat_smaller,v0,entryAt,zeroAt]
  refine ⟨s.ord,s.inside,s.top,?_,s.ordered,(sat_onlyOne I F h).trans s.unique⟩
  intro X
  have r := sat_realizes (v:=push v X) I.succ F.succ 0 h
  exact ⟨r.trans (s.interval X),r.trans (s.list X)⟩

theorem sat_bounds {I F B H W : Fin n} (p : Classification (v B) (v H) (v W))
    (h : Material.indexed (v I) (v F)) : Sat (bounds I F B H W) v := by
  obtain ⟨T,P,A,D,E,c,s,u,k,_,b⟩ := p.assignments _ _ h
  refine (sat_ex _).mpr ⟨lower T (v I) P A, (sat_ex _).mpr ⟨capacity T D E,
    (sat_ex _).mpr ⟨c,(sat_and ..).mpr ⟨?_,?_⟩⟩⟩⟩
  · exact sat_endpoints h s u k rfl rfl
  exact sat_spectrum h b

theorem sat_assignments {B H W : Fin n} (p : Classification (v B) (v H) (v W)) :
    Sat (allAssignments B H W) v := by
  simp only [allAssignments,sat_all,sat_imp,sat_family,v1,v0,entryAt,zeroAt]
  intro I f h
  exact sat_bounds p h

end ChoiceProofs.Logic.Paper
