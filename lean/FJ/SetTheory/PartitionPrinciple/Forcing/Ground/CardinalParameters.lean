import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.SmallOrdinal
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryTests
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Addresses
import FJ.SetTheory.PartitionPrinciple.Forcing.Permutations

/-! The three concrete cardinal parameters used in the construction.
Use the first length with non-small underlying type, and two
successors. All required bounds hold in the ambient type theory. -/
namespace DiagramStage.Construction
noncomputable section
variable {A B C D : Type 1}


open HorizontalSuffix (Thin lt)
open DiagramSelection (Cuts)
open DiagramForcing (Larger)

theorem pairingNat : Pairing Nat := by
  refine ⟨Size.same Nat,?_⟩
  have h (i : Nat) : Thin (fun p : Nat × Nat => p.1 = i) :=
    (Thin.nat.image (fun j => (i,j))).shrink
      (by rintro ⟨a,b⟩ e; exact ⟨b,trivial,Prod.ext e rfl⟩)
  obtain ⟨f,t⟩ := (Thin.seq h).total (x:=(0,0))
  exact (Size.same Nat).image f fun a =>
    let ⟨n,k⟩ := t a ⟨_,rfl⟩
    ⟨n,k.symm⟩

theorem Pairing.ofCapacity (B : Type 1) [Capacity B] : Pairing B :=
  ⟨Size.nat, (Size.same B).prod (Size.same B)⟩

namespace AboveSize

def start (B : Type 1) :=
  Classical.choose (least (fun _ : AboveSize B => True)
    (let ⟨x⟩ := anyPoint B; ⟨x,trivial⟩))

instance index (B : Type 1) : Index (AboveSize B) where
  le x y := prior x y ∨ x = y
  rfl := .inr rfl
  trans := by
    rintro x y z (a|rfl) (b|rfl)
    · exact .inl (Zermelo.trans a b)
    · exact .inl a
    · exact .inl b
    · exact .inr rfl
  antisymm := by
    rintro x y (a|e) (b|d)
    · exact (Zermelo.irrefl _ (Zermelo.trans a b)).elim
    · exact d.symm
    · exact e
    exact e
  first := start B
  later x y := by
    rcases total x y with h|e|h
    · exact ⟨y,.inl h,.inr rfl⟩
    · exact ⟨y,.inr e,.inr rfl⟩
    exact ⟨x,.inr rfl,.inl h⟩


theorem strict {x y : AboveSize B} : lt x y ↔ prior x y := by
  constructor
  · rintro ⟨a,b⟩
    exact a.resolve_right b
  exact fun h => ⟨.inl h,fun e =>
    Zermelo.irrefl _ (show prior x x by rw [← e] at h; exact h)⟩

theorem firstLe (i : AboveSize B) : Index.first ≤ i := by
  let h : ∃ x : AboveSize B, True := ⟨i,trivial⟩
  have t := (Classical.choose_spec (least _ h)).2
  rcases total (start B) i with a|b|c
  · exact .inl a
  · exact .inr b
  exact (t i c trivial).elim

def calendar (p : Pairing B) : Calendar (AboveSize B) where
  first := firstLe
  line a b := by
    rcases total a b with h|h|h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    exact .inr (.inl h)
  wf := Subrelation.wf (fun e => strict.mp e) wfPrior
  long f := by
    obtain ⟨x,h⟩ := bounded p f
    exact ⟨x,fun i => .inl (h i)⟩
  initial a := by
    intro h
    have s : Size B {x // lt x a} :=
      (before a).via (fun t => ⟨t.val,strict.mp t.property⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun i : Prior prior a => i.val) e))
    exact tooLarge B (s.under h)
  succ a := Classical.choose (least _ (later p a))
  grows a := strict.mpr (Classical.choose_spec (least _ (later p a))).1
  next a b h := by
    have k := (Classical.choose_spec (least _ (later p a))).2
    rcases total (Classical.choose (least _ (later p a))) b with m|e|n
    · exact .inl m
    · exact .inr e
    exact (k b n (strict.mp h)).elim

theorem increase (p : Pairing B) : Larger B (AboveSize B) :=
  ⟨tooLarge B,timesBound p⟩

theorem tiny (h : Tiny B) : Tiny (AboveSize B) :=
  (h.functions (Tiny.base Prop)).via AboveSize.key (fun _ _ e => ext e)

instance (B κ : Type 1) [FitsRows B κ] : FitsRows (AboveSize B) κ :=
  ⟨fun t => FitsRows.small (M:=B) (t.under (compareSize (tooLarge B)))⟩

theorem smallSets [Capacity B] (n : ¬Tiny B) : Size (AboveSize B) (Pool (AboveSize B)) := by
  let p := Pairing.ofCapacity B
  have small (x : AboveSize B) : Size B (Pool (Prior prior x)) := (before x).pools n
  have bound : Size (AboveSize B) (Σ x : AboveSize B, Pool (Prior prior x)) := by
    apply (timesBound p).via (fun d => (d.1,Classical.choose (small d.1) d.2))
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have z : i = j := (Prod.mk.inj e).1
    subst j
    exact congrArg (Sigma.mk i) (Classical.choose_spec (small i) (Prod.mk.inj e).2)
  let yes (u : Pool (AboveSize B)) := boundedBy p (u.property.fits n) (fun x => x.val)
  let cap (u : Pool (AboveSize B)) := Classical.choose (yes u)
  let q (u : Pool (AboveSize B)) (a : Prior prior (cap u)) := u.val a.val
  have fit (u : Pool (AboveSize B)) : Tiny (Subtype (q u)) :=
    u.property.via (fun y => ⟨y.val.val,y.property⟩) (fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun i : Subtype u.val => i.val) e)))
  let code (u : Pool (AboveSize B)) : Σ x : AboveSize B, Pool (Prior prior x) :=
    ⟨cap u,q u,fit u⟩
  let read (d : Σ x : AboveSize B, Pool (Prior prior x)) (x : AboveSize B) :=
    ∃ h : prior x d.1, d.2.val ⟨x,h⟩
  have eq (u : Pool (AboveSize B)) (x : AboveSize B) : read (code u) x ↔ u.val x :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨Classical.choose_spec (yes u) ⟨x,h⟩,h⟩⟩
  exact bound.via code (fun u v e => Subtype.ext (funext fun x =>
    propext (by rw [← eq,← eq,e])))

instance closed [Capacity B] : Capacity (AboveSize B) where
  room n J := (compareSize (tooLarge B)).under (Capacity.room (fun t => n (tiny t)) J)
  pool n := smallSets (fun t => n (tiny t))
  numbers := (compareSize (tooLarge B)).under Size.nat
  streams := by
    let p := Pairing.ofCapacity B
    have small (x : AboveSize B) : Size B (Nat → Prior prior x) := (before x).seq
    let up (f : Nat → AboveSize B) := Classical.choose (bounded p f)
    let cut (f : Nat → AboveSize B) (n : Nat) : Prior prior (up f) :=
      ⟨f n,Classical.choose_spec (bounded p f) n⟩
    have a : Size (AboveSize B) (Σ x : AboveSize B, Nat → Prior prior x) := by
      apply (timesBound p).via (fun d => (d.1,Classical.choose (small d.1) d.2))
      rintro ⟨i,u⟩ ⟨j,v⟩ e
      have z : i = j := (Prod.mk.inj e).1
      subst j
      exact congrArg (Sigma.mk i) (Classical.choose_spec (small i) (Prod.mk.inj e).2)
    exact a.image (fun t n => (t.2 n).val) fun f => ⟨⟨up f,cut f⟩,rfl⟩

end AboveSize


namespace RowLength
def firstPoint :=
  Classical.choose (least (fun _ : RowLength => True)
    ⟨start,trivial⟩)

instance index : Index (RowLength) where
  le x y := prior x y ∨ x = y
  rfl := .inr rfl
  trans := by
    rintro x y z (a|rfl) (b|rfl)
    · exact .inl (Zermelo.trans a b)
    · exact .inl a
    · exact .inl b
    · exact .inr rfl
  antisymm := by
    rintro x y (a|e) (b|d)
    · exact (Zermelo.irrefl _ (Zermelo.trans a b)).elim
    · exact d.symm
    · exact e
    exact e
  first := firstPoint
  later x y := by
    rcases total x y with h|e|h
    · exact ⟨y,.inl h,.inr rfl⟩
    · exact ⟨y,.inr e,.inr rfl⟩
    exact ⟨x,.inr rfl,.inl h⟩


theorem strict {x y : RowLength} : lt x y ↔ prior x y := by
  constructor
  · rintro ⟨a,b⟩
    exact a.resolve_right b
  exact fun h => ⟨.inl h,fun e =>
    Zermelo.irrefl _ (show prior x x by rw [← e] at h; exact h)⟩

theorem firstLe (i : RowLength) : Index.first ≤ i := by
  let h : ∃ x : RowLength, True := ⟨i,trivial⟩
  have t := (Classical.choose_spec (least _ h)).2
  rcases total (firstPoint) i with a|b|c
  · exact .inl a
  · exact .inr b
  exact (t i c trivial).elim

def calendar : Calendar (RowLength) where
  first := firstLe
  line a b := by
    rcases total a b with h|h|h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    exact .inr (.inl h)
  wf := Subrelation.wf (fun e => strict.mp e) wfPrior
  long f := by
    obtain ⟨x,h⟩ := bounded (Tiny.base Nat) f
    exact ⟨x,fun i => .inl (h i)⟩
  initial a := by
    intro h
    have s : Tiny {x // lt x a} :=
      (before a).via (fun t => ⟨t.val,strict.mp t.property⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun i : Prior prior a => i.val) e))
    exact high (s.under h)
  succ a := Classical.choose (least _ (later a))
  grows a := strict.mpr (Classical.choose_spec (least _ (later a))).1
  next a b h := by
    have k := (Classical.choose_spec (least _ (later a))).2
    rcases total (Classical.choose (least _ (later a))) b with m|e|n
    · exact .inl m
    · exact .inr e
    exact (k b n (strict.mp h)).elim

instance : Capacity RowLength := capacity

end RowLength

abbrev CodeSize := AboveSize RowLength
abbrev Labels := AboveSize CodeSize

namespace Ordinals
def schedule : Calendar CodeSize := AboveSize.calendar (Pairing.ofCapacity RowLength)
def rows : Calendar RowLength := RowLength.calendar

instance cuts : Cuts RowLength where
  toLE := RowLength.index.toLE
  start := Index.first
  trans := @LiftedProbe.Order.trans RowLength _
  bound := rows.long

theorem large : DiagramForcing.Ample RowLength RowLength := Capacity.large

theorem length : Size CodeSize RowLength := compareSize (AboveSize.tooLarge RowLength)

theorem reserve : Larger CodeSize Labels :=
  AboveSize.increase (Pairing.ofCapacity CodeSize)

theorem small (a : RowLength) : Tiny {x : RowLength // x ≤ a} := by
  obtain ⟨b,h⟩ := RowLength.later a
  apply (RowLength.before b).via (fun t => ⟨t.val,
    RowLength.strict.mp (HorizontalSuffix.ltSide t.property (RowLength.strict.mpr h))⟩)
  exact fun _ _ e => Subtype.ext (congrArg (fun i : Prior RowLength.prior b => i.val) e)

end Ordinals
end
end DiagramStage.Construction

open DiagramStage.Construction.Ordinals
#print axioms schedule
#print axioms length
#print axioms reserve
#print axioms small
