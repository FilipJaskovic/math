import FJ.SetTheory.PartitionPrinciple.OneSort.Interpret
import FJ.SetTheory.PartitionPrinciple.Cardinals.LocalTypes

/-! The two internal injections for a nonwellorderable domain and its quotient. -/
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

theorem out :
    (picture s.bits (wordName m) s.main.lowOut).Supported s.q :=
  wordsFixed (A:=s.sets.basis (a:=s.a) rfl) s.sets.pos.fix
    (fun g k => ⟨⟨g,k⟩,rfl⟩) ⟨_,s.base⟩ s.clauses.lowOut

theorem into :
    (picture s.bits point s.main.lowIn).Supported s.q :=
  pointFixed (A:=s.sets.basis (a:=s.a) rfl) s.sets.pos.fix
    (fun g k => ⟨⟨g,k⟩,rfl⟩) s.clauses.lowIn

structure Inspected (e : State R.Pos R.I) : Prop where
  words : Lexicon m e
  small : Bounded.Ready s.a.dia e
  lowOut : Frame.Prepared s.bits (wordName m) s.main.lowOut e
  lowIn : Frame.Prepared s.bits point s.main.lowIn e

theorem inspect : Possible s.Inspected := by
  have v := (prepareLines s.bits (wordName m) s.main.lowOut).and
    (prepareLines s.bits point s.main.lowIn)
  apply ((lexicon (m:=m) ⟨_,s.base⟩).and ((Bounded.prepare s.a.dia).and v)).map
  exact fun _ ⟨r,u,t,g⟩ => ⟨r,u,t,g⟩

theorem parents (h : Good R e) (f : Located R e) (v : (Event.down e.d).seen s.q) :
    Decodes h (Tokens.simple (inParents s.sets)) point (Material.el (h.sort true)) := by
  apply h.simple
  intro z
  refine (h.inSide f.toSides _ z).trans ?_
  constructor
  · rintro ⟨i,u,l,b⟩
    obtain ⟨r,d,t⟩ := h.holds f u v
    exact ⟨r,i,d,u,⟨t,l⟩,b⟩
  rintro ⟨_,i,_,u,⟨_,l⟩,b⟩
  exact ⟨i,u,l,b⟩

open Material.Cardinals

def Local {V : Type 2} [Material.Language V] (X E H : V) :=
  WO X ∨ ∃ i j, Material.Injection (Material.rows X E) (Material.el H) i ∧
    Material.Injection (Material.el H) (Material.el X) j

variable {x y : R.Point} (c : Compare (input x y))

theorem internal [SmallFrame R] : Possible (fun e => (R.run.filter e).seen c.endMark →
    ∀ h : Good R e, ∀ [Material.Sets (R.V e)], Input h x y →
    Local (h.read.see x) (h.read.see y) (h.sort true)) := by
  apply (c.inspect.and c.dialogue).map
  rintro e ⟨l,k⟩ u h _ d
  obtain ⟨L,t,b⟩ := k u
  have D := d.elements b
  have Q := d.quotient b l.words
  have P := c.parents h d.family b.present
  rcases t with o|⟨a,j⟩
  · left
    obtain ⟨r,k,r'⟩ := b.present
    have g : (Event.down e.d).seen c.a.dia := ⟨r,k,trans c.le r'⟩
    refine ⟨_,Bounded.wellordered h l.small g ?_⟩
    intro z m
    obtain ⟨r,i,_,k,w,t⟩ := (D.names _).mp m
    exact ⟨i,k,o _ _ w,t⟩
  exact .inr ⟨_,_,injects Q P l.lowOut c.out a,injects P D l.lowIn c.into j⟩

end Compare

end Construction.Plain
end
end DiagramStage
