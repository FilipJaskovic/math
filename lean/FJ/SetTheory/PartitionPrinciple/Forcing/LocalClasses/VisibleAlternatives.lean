import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.GraphImage
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.FrozenFibre

/-!
A comparison in terms of symmetric names. Describe the alternatives
with no reference to the predicate that a token occurs, the generic
filter, or the ground indexing of the labels. Only specific graphs
are used. Each graph is identified below with the evaluation of the
corresponding list of clauses.
-/
namespace Assemble
open DiagramForcing.Ground DiagramSelection
variable {I J A B M : Type 1}

structure Five (A : Type 1) where
  lowOut : (A → Prop) → A → Prop
  lowIn : A → A → Prop
  highOut : (A → Prop) → A → Prop
  highIn : Packet DiagramForcing.Two PUnit.{2} A → A → Prop
  room : A → A → Prop

namespace Five
variable (k : Five A)

/-- All parameters here can be taken inside the symmetric model. -/
def certificate (X : A → Prop) (R : A → A → Prop) (old P O : A → Prop) :=
  (∀ a, X a → old a) ∨
  (Injects (image X R) P k.lowOut ∧ Injects P X k.lowIn) ∨
  (Injects (image X R) (fun a => P a ∨ O a) k.highOut ∧
   Injects P O k.room ∧ Injects (twoCopies O) X k.highIn)

theorem finish {X : A → Prop} {R : A → A → Prop} {old P O : A → Prop}
    (v : k.certificate X R old P O)
    (pick : Test.Pick M) (code : ∀ i, old i → M)
    (sep : ∀ i j h l, code i h = code j l → i = j)
    (disj : ∀ a, O a → ¬P a) :
    ∃ j, Injects (image X R) X j := by
  rcases v with v|⟨u,t⟩|⟨u,h,t⟩
  · exact selectByCode pick X R (fun i p => code i (v i p)) (fun i j _ _ => sep i j _ _)
  · exact ⟨_,u.comp t⟩
  exact ⟨_,high disj u h t⟩

end Five
end Assemble

namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

open Tokens Assemble
namespace Language
variable {A T : Type 1} [Order T] (L : Language D I W) {d : Cone D} {e : Cone T}
  {small : I → Prop} {P O : D → I → Prop} {c : Four D I W} {a : T → I → I → Prop}
  {back : T → D} {has : T → I → Prop} {P' F : T → I → Prop}

def graphs (d : Cone D) (e : Cone T) (c : Four D I W) (a : T → I → I → Prop)
    (f : I → A) : Five A where
  lowOut := relabel (rename f) f (L.byClass d c.lowOut)
  lowIn := relabel f f (rowsAt d c.lowIn)
  highOut := relabel (rename f) f (L.byClass d c.highOut)
  highIn := relabel (packet f) f (rowsAt d c.highIn)
  room := relabel f f (rowsAt e a)

theorem certifyFive (l : FibreLink back has P O P' F)
    (main : L.casesAt small P O c) (other : Checked (simple P') (simple F) a)
    (along : ∀ s, e.seen s → d.seen (back s))
    (cover : ∀ i, ∃ s, e.seen s ∧ has s i) (generic : L.meets d)
    (f : I → A) (fi : Function.Injective f) (R : A → A → Prop)
    (row : ∀ i, L.set d i → rename f (L.contains d (L.row i)) = R (f i)) :
    (L.graphs d e c a f).certificate (image (L.set d) f) R
      (image small f) (image (unionAt d P) f) (image (unionAt d O) f) ∧
      ∀ z, image (unionAt d O) f z → ¬ image (unionAt d P) f z := by
  refine ⟨?_,disjointImages f fi ?_⟩
  · have change : image (L.quotient d) (rename f) = image (image (L.set d) f) R :=
      imageClasses f _ _ _ row
    rcases main with v|⟨u,t⟩|⟨u,t⟩
    · left
      rintro _ ⟨i,⟨r,_,w⟩,rfl⟩
      exact ⟨i,v r i w,rfl⟩
    · have y := (L.classGraph generic u).relabelled (rename_inj f fi) fi
      rw [change] at y
      exact .inr (.inl ⟨y,(unionGraph d t).relabelled fi fi⟩)
    have x := L.classGraph generic u
    have z := unionGraph d t
    rw [either] at x
    rw [two] at z
    have y := x.relabelled (rename_inj f fi) fi
    have w := z.relabelled (packet_inj f fi) fi
    rw [change,imageUnion] at y
    rw [imagePair] at w
    exact .inr (.inr ⟨y,(l.receive along cover other).relabelled fi fi,w⟩)
  rintro i ⟨s,_,v⟩ ⟨r,_,u⟩
  exact l.apart _ _ _ u v

end Language
end
end LocalClasses
#print axioms LocalClasses.Language.certifyFive
#print axioms Assemble.Five.finish
