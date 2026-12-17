import FJ.SetTheory.PartitionPrinciple.Forcing.Records
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.VertexAction

/-! Relabel all admitted names at once. Closure of the stock under
byAction is used only for ground names and ground permutations. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

def Translated (g : G) (F F' : I → κ → Bool) := ∀ i ξ, F' (g • i) ξ = F i ξ

theorem Translated.inv (u : Translated g F F') : Translated (Inv.inv g) F' F :=
  fun i ξ => by rw [← u,undoAct]

theorem Marked.Live.move {t : Marked J κ} (u : Translated g F F') (h : Live F t) :
    Live F' (g • t) := by
  intro i ξ b k
  have v := h (Inv.inv g • i) ξ b k
  rw [← u, undoAct] at v
  exact v

namespace Ground
variable {A B : Table J κ}

theorem Supports.move (g : G) (h : Supports q A) : Supports (g • q) (send g A) := by
  intro t e
  rw [← sendMul]
  apply (Marked.space J κ).moveCode h
  intro i k
  rw [Action.compose]
  exact e _ ((J.moved g q i).mpr k)

theorem Same.move (u : Translated g F F') (h : Same F q A B) :
    Same F' (g • q) (send g A) (send g B) := by
  obtain ⟨t,rfl,b,v⟩ := h
  exact ⟨g • t,rfl,b.move u,Equates.move g v⟩

def Stock.Stable (Z : Stock J κ) :=
  ∀ (g : G) {A}, Z.allows A → Z.allows (send g A)

namespace Rows

variable {R : Rows J κ q} {r s : Above q}

theorem Local.move (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) (p : R.Local F r A) : R.Local F' s (send g A) := by
  obtain ⟨a,b,t,f,l,v⟩ := p
  refine ⟨m g a,e.symm ▸ b.move g,g • t,?_,l.move u,R.test_move h v⟩
  exact (congrArg (g • ·) f).trans e.symm

theorem Local.back (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) (p : R.Local F' s B) : R.Local F r (send (Inv.inv g) B) :=
  p.move m h.inv u.inv (by rw [e,cancelAct])

def relabel (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) : R.Classes F r → R.Classes F' s :=
  Quotient.lift (fun a : R.Rep F r => Quotient.mk _
    ⟨send g a.val,a.property.move m h u e⟩) (by
    intro a b k
    apply Quotient.sound
    change Same F' s.val (send g a.val) (send g b.val)
    rw [e]
    exact Same.move u k)


theorem relabel_inj (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) : Function.Injective (relabel (R:=R) m h u e) := by
  intro x y k
  induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
      have w : Same F' s.val (send g x.val) (send g y.val) := Quotient.exact k
      have z := w.move u.inv
      rw [e,cancelAct,← sendMul,← sendMul,Group.left_inv,sendIdent,sendIdent] at z
      exact Quotient.sound z

theorem relabel_onto (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (e : s.val = g • r.val) : Function.Surjective (relabel (R:=R) m h u e) := by
  intro x
  induction x using Quotient.inductionOn with | _ x =>
    refine ⟨Quotient.mk _ ⟨_,x.property.back m h u e⟩,Quotient.sound ?_⟩
    change Same F' s.val (send g (send (Inv.inv g) x.val)) x.val
    rw [← sendMul,Group.right_inv,sendIdent]
    exact Same.refl _ _ _

variable {H : Type 1} [Group H] [Action H (Above q)] [OrderedAction H (Above q)]

def byAction (m : R.stock.Stable) (h : J.Fix q g) (u : Translated g F F')
    (a : H) (e : ∀ r : Above q, (a • r).val = g • r.val) (i : J.Intersections q) :
    Rename a (R.family F i) (R.family F' i) where
  atR := fun {r} => relabel m h u (e r)
  unique r := relabel_inj m h u (e r)
  all r := relabel_onto m h u (e r)
  go := by
    intro r s k x
    induction x using Quotient.inductionOn with | _ x => rfl

end Rows
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Rows.byAction
