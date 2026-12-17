import FJ.SetTheory.PartitionPrinciple.Models.Wide.PossibleCodes

/-! A comparison may have partial edges on a ground array. Density
at each fixed input suffices for totality on the selected structure. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K


namespace Basis
variable (B : Basis G I K)
  {D W : Type 1} [Order D] [Action G D] [Action G W]

def decides (f : B.Trial → D → W → I → Prop) : Clauses B.Below D W I :=
  fun c r w i => B.onAll c.val (fun x => f x r w i)

def openGraph (f : B.Trial → D → W → I → Prop) :=
  Ground.Fixing.translateLabels G (B.decides f)

structure Valid (X : B.Trial → Tokens D W) (Y : B.Trial → D → I → Prop)
    (f : B.Trial → D → W → I → Prop) : Prop where
  moves : ∀ g : G, ∀ x r w i, f x r w i → f (g • x) (g • r) (g • w) (g • i)
  names : ∀ x, ∀ {r w i}, f x r w i → (X x).live r w ∧ Y x r i
  compare : ∀ x, ∀ {r s w i w' j t}, f x r w i → f x s w' j → r ≤ t → s ≤ t →
    ((X x).same r w s w' t ↔ i = j)
  dense : ∀ (c : B.Below) r w, ∃ d : Bits I K, c.val.Extends d ∧
    ((∃ i, B.onAll d (fun x => f x r w i)) ∨ B.onAll d (fun x => ¬ (X x).live r w))

variable {B} {X : B.Trial → Tokens D W} {Y : B.Trial → D → I → Prop}
    {f : B.Trial → D → W → I → Prop}

theorem Valid.sound (h : B.Valid X Y f) (x : B.Trial) {r w i}
    (s : (B.openGraph f).slice (fun b => b.val.Read x.val) r w i) : f x r w i := by
  obtain ⟨_,b,g,d,r,w,j,u,rfl,rfl,rfl,rfl⟩ := s
  let v := Inv.inv g • x
  have eq : g • v = x := undoAct g x
  have m := (B.through B.input).moves g v d
  rw [eq] at m
  have l := h.moves g v r w j (u v (m.mp b))
  rwa [eq] at l

theorem Valid.test (h : B.Valid X Y f) (r : D) (w : W) :
    ∀ c : Bits I K, ∃ d, c.Extends d ∧ B.onAll d
      (fun x => (X x).live r w → ∃ i,
        (B.openGraph f).slice (fun b => b.val.Read x.val) r w i) := by
  intro c
  by_cases a : c.Agree B.base
  · obtain ⟨l,m,n⟩ := Bits.combine a
    obtain ⟨d,o,t⟩ := h.dense ⟨l,n⟩ r w
    refine ⟨d,m.next o,fun x k u => ?_⟩
    rcases t with ⟨i,y⟩|y
    · let b : B.Below := ⟨d,n.next o⟩
      exact ⟨i,b,k,1,b,r,w,i,y,Action.ident _,Action.ident _,Action.ident _,Action.ident _⟩
    exact (y x k u).elim
  exact ⟨c,Bits.Extends.self _,fun x l => (a (fun {i j b v} m n =>
    (l _ _ _ m).symm.trans (x.reads _ _ _ n))).elim⟩

end Basis

end
end DiagramForcing
