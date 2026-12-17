import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FiniteConstruction

/-! Reindexing the branches of a name or inserting repetitions
retains the atomic values *and* the exact dense probes. -/
namespace SymmetricTree
open DiagramForcing DiagramSelection LocalClasses
open LiftedProbe (Order)
open Tree
noncomputable section
namespace Basis
variable {P C ι α β γ : Type 1} [Order P]
  {a : ι → Option C} {b : α → Option C} {t : β → Option C} {u : γ → Option C}
  {x : ι → Name C} {y : α → Name C} {z : β → Name C} {w : γ → Name C}
  {r s v k : Name C} {A : P → Prop}
variable (R : Basis P C)


section
local instance : Group PUnit.{2} where
  mul _ _ := PUnit.unit
  inv _ := PUnit.unit
  ofNat := PUnit.unit
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

local instance {V : Type 1} : Action PUnit.{2} V where
  smul _ x := x
  ident _ := rfl
  compose _ _ _ := rfl

local instance : OrderedAction PUnit.{2} P where
  mono _ {_ _} h := h

theorem memSame (h : r ≈ₜ s) (b : v ≈ₜ k) : R.mem r v = R.mem s k :=
  R.congr_mem (G:=PUnit.{2}) (fun _ _ _ => Iff.rfl) h b

theorem eqSame (h : r ≈ₜ s) (b : v ≈ₜ k) : R.eq r v = R.eq s k := by
  apply Value.ext
  intro p
  exact (R.eq_move (g:=(1:PUnit.{2})) (p:=p) (w:=r) (z:=v) (fun _ _ _ => Iff.rfl)
    (by rwa [Name.move_one]) (by rwa [Name.move_one])).symm

end

def Correspond (a : ι → Option C) (x : ι → Name C)
    (t : β → Option C) (z : β → Name C) (i : ι) (j : β) :=
  a i = t j ∧ x i ≈ₜ z j

theorem findSame (h : node ι a x ≈ₜ node β t z) {b : ι → Value P} {c : β → Value P}
    (e : ∀ i j, Correspond a x t z i j → b i = c j) :
    R.find a b = R.find t c := by
  funext p
  apply propext
  constructor
  · rintro ⟨i,l,d⟩
    obtain ⟨j,v,y⟩ := (matching.mp h).1 i
    rw [v] at l
    rw [e i j ⟨v,y⟩] at d
    exact ⟨j,l,d⟩
  rintro ⟨j,l,d⟩
  obtain ⟨i,v,y⟩ := (matching.mp h).2 j
  rw [← v] at l
  rw [← e i j ⟨v,y⟩] at d
  exact ⟨i,l,d⟩


theorem faultSame (h : node ι a x ≈ₜ node β t z)
    {k : ι → α → Value P} {m : β → γ → Value P}
    (e : ∀ i j, Correspond a x t z i j → R.find b (k i) = R.find u (m j)) :
    R.fault a b k = R.fault t u m := by
  funext p
  apply propext
  constructor
  · rintro ⟨i,l,d⟩
    obtain ⟨j,v,y⟩ := (matching.mp h).1 i
    rw [v] at l
    rw [e i j ⟨v,y⟩] at d
    exact ⟨j,l,d⟩
  rintro ⟨j,l,d⟩
  obtain ⟨i,v,y⟩ := (matching.mp h).2 j
  rw [← v] at l
  rw [← e i j ⟨v,y⟩] at d
  exact ⟨i,l,d⟩

theorem eqChecks (h : r ≈ₜ s) (l : v ≈ₜ k) (d : R.eqProbes r v A) :
    R.eqProbes s k A := by
  induction r generalizing s v k with
  | node ι a x ih =>
    cases s with | node β t z =>
    cases v with | node α b y =>
    cases k with | node γ u w =>
    let e := fun i j => R.eq (x i) (y j)
    let f := fun i j => R.eq (z i) (w j)
    have left : ∀ i j, Correspond a x t z i j → R.find b (e i) = R.find u (f j) :=
      fun i j q => R.findSame l (fun _ _ m => R.eqSame q.2 m.2)
    have right : ∀ i j, Correspond b y u w i j →
        R.find a (fun m => e m i) = R.find t (fun m => f m j) :=
      fun i j q => R.findSame h (fun _ _ m => R.eqSame m.2 q.2)
    rw [eqProbes] at d ⊢
    rcases d with o | ⟨i,p⟩ | ⟨i,p⟩ | ⟨i,j,p⟩
    · left
      exact o.trans (funext fun p => propext (or_congr
        (congrFun (R.faultSame h left) p).to_iff (congrFun (R.faultSame l right) p).to_iff))
    · obtain ⟨j,v⟩ := (matching.mp h).1 i
      exact .inr (.inl ⟨j,p.trans (left i j v)⟩)
    · obtain ⟨j,v⟩ := (matching.mp l).1 i
      exact .inr (.inr (.inl ⟨j,p.trans (right i j v)⟩))
    obtain ⟨i',_,h'⟩ := (matching.mp h).1 i
    obtain ⟨j',_,l'⟩ := (matching.mp l).1 j
    exact .inr (.inr (.inr ⟨i',j',ih i h' l' p⟩))

theorem memChecks (h : r ≈ₜ s) (l : v ≈ₜ k) (d : R.memProbes r v A) :
    R.memProbes s k A := by
  cases v with | node α b y =>
  cases k with | node γ u w =>
  rcases d with q|⟨j,q⟩
  · exact .inl (q.trans (R.findSame l (fun _ _ m => R.eqSame h m.2)))
  obtain ⟨j',_,p⟩ := (matching.mp l).1 j
  exact .inr ⟨j',R.eqChecks h p q⟩

end Basis
end
end SymmetricTree
#print axioms SymmetricTree.Basis.memChecks
