import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Carried
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Mixtures

/-! Scaling the finite mixture in each new layer. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

namespace Merger
open MergerWords Word

def d (p : Weight) := (1-p.height)/3
theorem room (p : Weight) : 0 < d p := by
  have a := p.small
  unfold d; grind
theorem gap (p : Weight) : p.height + 2*d p < 1 := by
  have a := p.small
  unfold d; grind

def attach (p q : Weight) : Weight where
  height := p.height + d p * (1+q.height)
  cost := d p * min (1/2) q.cost
  pos := by
    have a := p.pos; have b := q.pos
    have h := Rat.mul_pos (room p) (show 0 < 1+q.height by grind)
    grind
  small := by
    have a := gap p
    have b := q.small
    have e := Rat.mul_lt_mul_of_pos_left (show 1+q.height < 2 by grind) (room p)
    grind
  charged := by
    have a := q.charged
    have b : (0:Rat) < 1/2 := (Rat.lt_div_iff (by decide)).mpr (by grind)
    exact Rat.mul_pos (room p) (by grind)
  bounded := by
    have m := Rat.mul_le_mul_of_nonneg_left
      (show min (1/2) q.cost ≤ 1 by have k := q.bounded; grind) (Rat.le_of_lt (room p))
    have t := p.pos
    unfold d at *
    grind

variable {T K : Type 1} [Monoid T] [Action T K]
  (w : T → Weight) (v : K → Weight)

def value : Word T K → Weight
  | old x => w x
  | step u x => attach (value u) (v x)

variable {z u : Word T K} {x y : K}

theorem starts (u : Word T K) (x : K) : u ≤ step u x := by
  apply Monoid.leIff.mpr
  exact ⟨step 1 x,by rw [stepAct,Monoid.mulOne]⟩

theorem part (h : z ≤ step u x) (k : ¬z ≤ u) : ∃ b, z = step u b ∧ b ≤ x := by
  have a := rankLe h
  have e : rank z = rank (step u x) :=
    Nat.le_antisymm a (Nat.lt_of_not_ge (fun q => k (beforeStep h q)))
  obtain ⟨t,p⟩ := sameRank h e
  cases z with
  | old => contradiction
  | step z b =>
    obtain ⟨rfl,_⟩ := step.inj p
    exact ⟨b,rfl,stepLE.mp h⟩

theorem shorter : Gap (value w v) u (step u x) := by
  let p := value w v u
  have a := room p
  refine ⟨d p/2,by grind,?_,?_⟩
  · change p.height + _ < p.height + d p * (1+(v x).height)
    have t := Rat.mul_pos a (v x).pos
    rw [Rat.mul_add,Rat.mul_one]
    grind
  intro b e k
  obtain ⟨y,rfl,_⟩ := part e k
  change d p * min (1/2) (v y).cost ≤ d p/2
  have t := Rat.mul_le_mul_of_nonneg_left (show min (1/2) (v y).cost ≤ 1/2 by grind)
    (Rat.le_of_lt a)
  grind


theorem longer (s : Sound v) (h : x ≤ y) (k : ¬ y ≤ x) :
    Gap (value w v) (step u x) (step u y) := by
  obtain ⟨c,r,t,g⟩ := s h k
  let p := value w v u
  have a := room p
  refine ⟨d p * c,Rat.mul_nonneg (Rat.le_of_lt a) r,?_,?_⟩
  · change p.height + d p * (1+(v x).height) + _ < p.height + d p * (1+(v y).height)
    have k := Rat.mul_lt_mul_of_pos_left t a
    rw [Rat.mul_add] at k
    rw [Rat.mul_add,Rat.mul_add]
    grind
  intro z e n
  obtain ⟨b,rfl,l⟩ := part e (fun m => n (trans m (starts u x)))
  have b' := g _ l (fun q => n (stepLE.mpr q))
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt a)

theorem retained (e : EmbedOrder T (Word T K)) (h : ∀ x, e.run x = old x) :
    Lasts e w (value w v) := by
  refine ⟨fun x => by rw [h]; rfl,?_⟩
  intro x y p _ g r yr xr
  rw [h] at yr xr
  obtain ⟨_,rfl⟩ := noDivisors yr
  exact g _ (oldLE.mp yr) (fun k => xr (oldLE.mpr k))

theorem sound (a : Sound w) (b : Sound v) : Sound (value w v) := by
  intro z u
  induction u with
  | old x =>
    intro h k
    obtain ⟨y,rfl⟩ := noDivisors h
    obtain ⟨c,l,t,g⟩ := a (oldLE.mp h) (fun q => k (oldLE.mpr q))
    refine ⟨c,l,t,?_⟩
    intro m e n
    obtain ⟨u,rfl⟩ := noDivisors e
    exact g _ (oldLE.mp e) (fun t => n (oldLE.mpr t))
  | step u y ih =>
    intro h k
    by_cases q : z ≤ u
    · by_cases p : u ≤ z
      · rw [Order.antisymm q p]; exact shorter w v
      exact Gap.trans (ih q p) (shorter w v)
    obtain ⟨x,rfl,l⟩ := part h q
    exact longer w v b l (fun p => k (stepLE.mpr p))

end Merger

namespace Attachment
open MergerWords
variable {T P L : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T]

theorem extension (D : DiagramStage.Attachment L P T) (t : List L) (h : ∀ i, i ∈ t)
    {w : T → Weight} (s : Sound w) :
    ∃ v, Sound v ∧ Lasts D.out.low w v := by
  obtain ⟨a,k⟩ := Mixing.mix D.parent s t h
  exact ⟨_,Merger.sound w a s k,Merger.retained w a _ (fun _ => rfl)⟩

end Attachment
end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Attachment.extension
