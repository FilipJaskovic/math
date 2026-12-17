import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.SupportBounds

/-!
The negative assertion as a statement entirely about ground forcing
values. K indexes fixed tags. The input indices L describe a tuple
of parent arguments, with L empty for an ordinal enumeration.
-/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

namespace Setup

variable {S : Setup M N} {K L : Type 1}

abbrev Decisions (S : Setup M N) (κ K L : Type 1) :=
  K → (L → labels N) → labels N → Value (Marked S.ground κ)

namespace Decisions

variable (R : S.Decisions κ K L) (a : Marked S.ground κ)

def supported :=
  ∃ U : labels N → Prop, Size M (Subtype U) ∧
    ∀ g : permutations N, Pins U g → ∀ d k x i, (R k x i).holds d →
      (R k (fun l => g • x l) (g • i)).holds (g • d)

def functional :=
  ∀ d, a ≤ d → ∀ k x i j, (R k x i).holds d → (R k x j).holds d → i = j

/-- Enlarge to cover the support while keeping the initial values. -/
theorem inside (s : R.supported) (h : R.functional a)
    {V : labels N → Prop} (v : Size M (Subtype V)) :
    ∃ b, a ≤ b ∧ b.dia.Full ∧ (∀ i, V i → b.dia.contains i) ∧
    ∃ u : MapTable b K L, ∀ d k x i, (R k x i).holds d → u.value d k x i := by
  obtain ⟨U,l,m⟩ := s
  obtain ⟨b,hb,f,t⟩ := S.markedCover a (l.either v)
  let y : MapTable b K L := {
    value d k x i := (R k x i).holds d
    up := fun y k => Value.stronger _ y k
    single := fun p => h _ (Order.trans hb p) _ _ _ _
    move := fun g e {_ _ _ _} => m g (fun i u => e i (t _ (.inl u))) _ _ _ _
  }

  exact ⟨b,hb,f,fun i z => t i (.inr z),y,fun _ _ _ _ k => k⟩

def reaches :=
  ∀ v, a ≤ v → ∀ i : labels N, i.1 = false →
    ∃ d k x, v ≤ d ∧ (∀ l, (x l).1 = true) ∧ (R k x i).holds d

/-- No ordinal-tagged tuples of parent labels decided in the ground
can cover all the children. Singletons already give the claimed gap. -/
theorem cannotCover (s : R.supported) (h : R.functional a)
    (width : Size M L) : ¬ R.reaches a := by
  intro c
  obtain ⟨b,g,f,_,u,t⟩ := R.inside a s h (S.site a.dia)
  apply S.noAll width f u
  intro v k i m
  obtain ⟨d,n,x,r,z,w⟩ := c v (Order.trans g k) i m
  exact ⟨d,n,x,r,z,t d n x i w⟩

variable (P : S.Decisions κ K PEmpty.{2})

theorem cannotList (s : P.supported) (h : P.functional a) :
    ¬ (∀ v, a ≤ v → ∀ i : labels N, i.1 = true →
      ∃ d k x, v ≤ d ∧ (P k x i).holds d) := by
  intro c
  obtain ⟨b,g,f,_,u,t⟩ := P.inside a s h (S.site a.dia)
  apply S.noParentList f u
  intro v k i m
  obtain ⟨d,n,x,r,w⟩ := c v (Order.trans g k) i m
  exact ⟨d,n,x,r,t d n x i w⟩

theorem cannotListFibre (s : P.supported) (h : P.functional a) (j : labels N)
    (l : j.1 = true) :
    ¬ (∀ v, a ≤ v → ∀ i, v.dia.Edge i j →
      ∃ d k x, v ≤ d ∧ (P k x i).holds d) := by
  intro c
  have size : Size M {i : labels N // i = j} :=
    (Size.nat (M:=M)).via (fun _ => 0) (fun u v _ => Subtype.ext (u.property.trans v.property.symm))
  obtain ⟨b,g,f,r,u,t⟩ := P.inside a s h size
  apply S.noFibreList f u l (r j rfl)
  intro v k i m
  obtain ⟨d,n,x,y,w⟩ := c v (Order.trans g k) i m
  exact ⟨d,n,x,y,t d n x i w⟩


end Decisions
end Setup

namespace Ordinals

/-- The two-variable table is read as: the value of the putative
injection at child i is the pair (k, parent j). -/
theorem gap {K : Type 1} (a : Marked S.ground RowLength)
    (R : S.Decisions RowLength K PUnit.{2}) :
    ¬ (R.supported ∧ R.functional a ∧ R.reaches a) := by
  rintro ⟨u,h,k⟩
  have size : Size CodeSize PUnit.{2} :=
    Size.nat.via (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)
  exact R.cannotCover a u h size k

end Ordinals
end
end DiagramStage.Construction
open DiagramStage.Construction
#print axioms Ordinals.gap
#print axioms Setup.Decisions.cannotList
#print axioms Setup.Decisions.cannotListFibre
