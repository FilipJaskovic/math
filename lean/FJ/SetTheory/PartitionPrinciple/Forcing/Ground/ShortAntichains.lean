import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinarySize

/-! The counting step in Proposition 16.2. A ground wellordering gives a
maximal antichain of positive conditions, including for an empty truth value.
All encodings in this file are made before interpreting any name. -/
namespace DiagramForcing.Bits
open DiagramStage.Construction
noncomputable section
variable {I κ M L : Type 1}

variable (A : Bits I κ → Prop)

def chosenAt : Bits I κ → Prop :=
  Zermelo.wf.fix (C:=fun _ => Prop) (fun c prev =>
    A c ∧ ∀ d h, prev d h → ¬ c.Agree d)

theorem chosenAt_iff (c : Bits I κ) :
    chosenAt A c ↔ A c ∧ ∀ d, Zermelo.earlier d c → chosenAt A d → ¬c.Agree d := by
  unfold chosenAt
  rw [WellFounded.fix_eq]

theorem selected : Antichain (chosenAt A) := by
  intro c d u v a
  rcases Zermelo.line c d with l|l|l
  · exact (((chosenAt_iff A _).mp v).2 c l u (fun k w => (a w k).symm)).elim
  · exact l
  exact (((chosenAt_iff A _).mp u).2 d l v a).elim

theorem predense (c : Bits I κ) (h : A c) : ∃ d, chosenAt A d ∧ c.Agree d := by
  by_cases t : ∃ d, chosenAt A d ∧ c.Agree d
  · exact t
  exact ⟨c,(chosenAt_iff A c).mpr ⟨h,fun d _ u v => t ⟨d,u,v⟩⟩,c.clear⟩

abbrev Short (I κ : Type 1) := {a : Bits I κ → Prop // Antichain a}

def shortName : Short I κ := ⟨chosenAt A,selected A⟩

/-- An antichain can be listed with gaps. No default condition is needed. -/
theorem listBound [Capacity M] (b : Size M κ) :
    Size (M → Option (Bits I κ)) (Short I κ) := by
  classical
  have h (a : Short I κ) := chainBound _ a.property b
  let f (a : Short I κ) := Classical.choose (h a)
  let g (a : Short I κ) (i : M) :=
    if k : ∃ c, f a c = i then some (Classical.choose k).val else none
  have mem (a : Short I κ) (c : Bits I κ) : (∃ i, g a i = some c) ↔ a.val c := by
    constructor
    · rintro ⟨i,l⟩
      unfold g at l
      split at l
      · rename_i k
        exact Option.some.inj l ▸ (Classical.choose k).property
      contradiction
    intro m
    let x : Subtype a.val := ⟨c,m⟩
    have k : ∃ d, f a d = f a x := ⟨x,rfl⟩
    exact ⟨f a x,by rw [show g a (f a x) = _ from dif_pos k,
      show Classical.choose k = x from Classical.choose_spec (h a) (Classical.choose_spec k)]⟩
  exact ⟨g,fun x y e => Subtype.ext (funext fun c => propext (by
    rw [←mem x,←mem y,e]))⟩

/-- Encode a family of subsets by one subset of the same infinite alphabet. -/
theorem pack {X Y : Type 1} (p : Pairing L) (a : Size L X) (b : Size (L → Prop) Y) :
    Size (L → Prop) (X → Y) := by
  obtain ⟨i,u⟩ := p.product a (Size.same L)
  obtain ⟨j,v⟩ := b
  let code (f : X → Y) (t : L) := ∃ x y, i (x,y) = t ∧ j (f x) y
  have read (f : X → Y) (x : X) (y : L) : code f (i (x,y)) ↔ j (f x) y := by
    constructor
    · rintro ⟨s,t,h,k⟩
      cases u h
      exact k
    exact fun k => ⟨x,y,rfl,k⟩
  exact ⟨code,fun f g e => funext fun x => v (funext fun y =>
    propext (by rw [←read f,←read g,e]))⟩

theorem count [Capacity M] (b : Size M κ) (p : Pairing L) (k : Size L M)
    (u : Size (L → Prop) (Option (Bits I κ))) :
    Size (L → Prop) (L → Short I κ) :=
  pack p (Size.same L) ((pack p k u).under (listBound b))

end
end DiagramForcing.Bits
