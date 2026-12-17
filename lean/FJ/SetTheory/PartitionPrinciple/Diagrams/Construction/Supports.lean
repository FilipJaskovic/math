import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity
import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Countable

/-! Small index sets for the two versions of the binary forcing. For a
row length representable in Type 0 the supports are exactly countable.
For the auxiliary large-alphabet construction retain Type 0 supports. -/
namespace DiagramStage.Construction
noncomputable section

universe u v w
variable {κ M : Type 1} {A : Type u} {B : Type v} {J L : Type}

/-- The cardinal cutoff for one condition, on a chosen enumeration. -/
def ShortIndex (κ : Type 1) (J : Type) := Tiny κ → Size Nat J

def ShortDomain (κ : Type 1) (A : Type u) :=
  ∃ J : Type, ShortIndex κ J ∧ Size J A

abbrev ShortPool (κ : Type 1) (A : Type u) :=
  {p : A → Prop // ShortDomain κ (Subtype p)}

theorem natSquare : Size Nat (Nat × Nat) := by
  open HorizontalSuffix in
    have h (i : Nat) : Thin (fun p : Nat × Nat => p.1 = i) :=
      (Thin.nat.image (fun j => (i,j))).shrink
        (by rintro ⟨a,b⟩ e; exact ⟨b,trivial,Prod.ext e rfl⟩)
    obtain ⟨f,t⟩ := (Thin.seq h).total (x:=(0,0))
    exact (Size.same Nat).image f fun a =>
      let ⟨n,k⟩ := t a ⟨_,rfl⟩
      ⟨n,k.symm⟩

/-- The binary support cutoff fits the alphabet of diagram slots. -/
class FitsRows (M κ : Type 1) : Prop where
  small : Tiny M → Tiny κ

instance (κ : Type 1) : FitsRows κ κ := ⟨id⟩

theorem Size.fitsRows (w : Size M κ) : FitsRows M κ := ⟨fun s => s.under w⟩

namespace ShortIndex
theorem nat : ShortIndex κ Nat := fun _ => Size.same Nat

theorem sum (a : ShortIndex κ J) (b : ShortIndex κ L) : ShortIndex κ (J ⊕ L) := by
  intro n
  obtain ⟨f,h⟩ := a n
  obtain ⟨g,k⟩ := b n
  apply natSquare.via (Sum.elim (fun i => (0,f i)) (fun j => (1,g j)))
  rintro (x|x) (y|y) <;> simp [Sum.elim]
  · exact fun e => h e
  exact fun e => k e

theorem option (a : ShortIndex κ J) : ShortIndex κ (Option J) := by
  intro n
  exact (a.sum nat n).image (Sum.elim some (fun _ => none))
    (by rintro (_|x); exact ⟨.inr 0,rfl⟩; exact ⟨.inl x,rfl⟩)

theorem lift [FitsRows M κ] (a : ShortIndex κ J) : ShortIndex M J :=
  fun n => a (FitsRows.small n)

theorem fits [Capacity M] [FitsRows M κ] (a : ShortIndex κ J) : Size M J := by
  by_cases n : Tiny M
  · exact Size.nat.under (a (FitsRows.small n))
  exact Capacity.room n J
end ShortIndex

namespace ShortDomain

theorem small (a : ShortDomain κ A) : Tiny A :=
  let ⟨J,_,t⟩ := a
  ⟨J,t⟩

theorem ofTiny (n : ¬Tiny κ) (a : Tiny A) : ShortDomain κ A :=
  let ⟨J,t⟩ := a
  ⟨J,fun u => (n u).elim,t⟩

theorem count (a : ShortDomain κ A) (n : Tiny κ) : Size Nat A :=
  let ⟨_,h,t⟩ := a
  (h n).under t

theorem ofCount (a : Size Nat A) : ShortDomain κ A :=
  ⟨Nat,ShortIndex.nat,a⟩

theorem under (a : ShortDomain κ A) (s : Size A B) : ShortDomain κ B :=
  let ⟨J,h,t⟩ := a
  ⟨J,h,t.under s⟩

theorem image (a : ShortDomain κ A) (f : A → B) (h : ∀ x, ∃ y, f y = x) :
    ShortDomain κ B :=
  a.under ((Size.same _).image f h)

theorem sub (a : ShortDomain κ A) (p : A → Prop) : ShortDomain κ (Subtype p) :=
  a.under ((Size.same _).sub p)

theorem fits [Capacity M] [FitsRows M κ] (a : ShortDomain κ A) : Size M A :=
  let ⟨_,s,t⟩ := a
  s.fits.under t

theorem indexed {X : A → Type v} (a : ShortDomain κ A) (q : ∀ i, ShortDomain κ (X i)) :
    ShortDomain κ (Σ i, X i) := by
  by_cases n : Tiny κ
  · obtain ⟨f,inj⟩ := a.count n
    let b i := (q i).count n
    apply ofCount
    apply natSquare.via (fun t => (f t.1,Classical.choose (b t.1) t.2))
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    have p : x = y := inj (Prod.mk.inj h).1
    subst y
    exact congrArg (Sigma.mk x) (Classical.choose_spec (b x) (Prod.mk.inj h).2)
  exact ofTiny n (a.small.indexed fun i => (q i).small)
end ShortDomain

theorem Size.supports [Capacity M] (a : Size M A) (h : Size M κ) :
    Size M (ShortPool κ A) := by
  classical
  by_cases n : Tiny M
  · let space (s : ShortPool κ A) := s.property.count (n.under h)
    let label (s : ShortPool κ A) := Classical.choose (space s)
    let list (s : ShortPool κ A) (i : Nat) :=
      if u : ∃ x, label s x = i then some (Classical.choose u).val else none
    have read (s : ShortPool κ A) (x : A) : s.val x ↔ ∃ i, list s i = some x := by
      constructor
      · intro t
        let y : Subtype s.val := ⟨x,t⟩
        have m : ∃ z, label s z = label s y := ⟨_,rfl⟩
        refine ⟨label s y,?_⟩
        simp only [list,dif_pos m,show Classical.choose m = y from
          Classical.choose_spec (space s) (Classical.choose_spec m)]
        rfl
      rintro ⟨i,e⟩
      unfold list at e
      split at e
      · rename_i u
        exact (Option.some.inj e) ▸ (Classical.choose u).property
      contradiction
    exact a.option.seq.via list fun s t e => Subtype.ext (funext fun x =>
      propext (by rw [read,read,e]))
  exact (a.pools n).via (fun s => ⟨s.val,s.property.small⟩)
    fun _ _ e => Subtype.ext (congrArg (fun s : Pool A => s.val) e)

end
end DiagramStage.Construction

namespace DiagramForcing
open DiagramStage.Construction

/-- A family is too large to be met by a single small condition. -/
def Ample (κ K : Type 1) :=
  ∀ {J : Type}, ShortIndex κ J → ∀ f : K → J, ¬Function.Injective f

theorem Ample.above {κ K : Type 1} (a : Ample κ κ) (h : Size K κ) : Ample κ K :=
  fun s _ t => let ⟨_,i⟩ := h; a s _ (t.comp i)

end DiagramForcing
