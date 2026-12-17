import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Margins

/-! Choose the interval of each new symbol and assign rational weights
recursively on the horizontal normal forms. An old exit also caps the
cost of each new word that has one. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

namespace Probe
open Element (original originalLE isOld)
variable {T S : Type 1} [Monoid T] [Symbols T S] [Joins T]
  {p q : S} {r x y : T} {u v z : Element T S} {w : T → Weight}
abbrev letter (T : Type 1) [Monoid T] {S : Type 1} [Symbols T S] (p : S) := Element.symbol T p

def below (T : Type 1) [Monoid T] {S : Type 1} [Symbols T S] (p : S) (x : T) :=
  original S x ≤ letter T p

omit [Joins T] in
theorem smallerKey (e : below T p x) : x ≤ Symbols.key p := by
  obtain ⟨q,rfl⟩ := Element.origLetter.mp e
  rw [Symbols.lift]
  exact append _ _

omit [Joins T] in
theorem band (p : S) (a : Sound w) : Nonempty (Band w (below T p) (coefficient T p)) :=
  bands (k := Symbols.key p) a ⟨1,initial _⟩ (fun _ => smallerKey)
    (fun h k => trans (originalLE.mpr k) h) (append _ _) (tooLong p)

def box (a : Sound w) (p : S) := Classical.choice (band p a)

theorem old (x : T) : Step.prior (original S x) := ⟨x,rfl⟩
theorem sym (p : S) : Step.symbol (letter T p) := ⟨p,rfl⟩
theorem anyForm (z : Element T S) :
    (∃ x, z = original S x) ∨ ∃ p : S, ∃ v, ¬Step.b ≤ v ∧
      z = letter T p*v ∧ Step.length v < Step.length z := by
  rcases Step.cases z with h|⟨_,v,⟨p,rfl⟩,e,g,l⟩
  · exact Or.inl h
  exact Or.inr ⟨p,v,e,g,l⟩

def outgoing (p : S) (v : Element T S) (x : T) :=
  Exit (letter T p) (letter T p*v) (original S x)

theorem unique (h : outgoing p v x) (k : outgoing p v y) : x = y :=
  Element.origInject (Order.antisymm
    (h.first k.above (fun a => a.notOld (sym _) (old _)))
    (k.first h.above (fun a => a.notOld (sym _) (old _))))

def cap (w : T → Weight) (p : S) (v : Element T S) : Rat := by
  classical
  exact if h : ∃ x, outgoing p v x then (w h.choose).cost else 1

theorem capPos (p : S) (v : Element T S) : 0 < cap w p v := by
  unfold cap
  split
  · exact (w _).charged
  decide

theorem capExact (h : outgoing p v x) : cap w p v = (w x).cost := by
  have b : ∃ y, outgoing p v y := ⟨x,h⟩
  unfold cap
  rw [dif_pos b,unique b.choose_spec h]

def inside (a : Sound w) (p : S) (v : Element T S) (z : Weight) : Weight where
  height := (box a p).u + (box a p).d*z.height
  cost := min (cap w p v) ((box a p).d*z.cost)
  pos := by
    have h := (box a p).starts
    have t := Rat.mul_pos (box a p).enabled z.pos
    grind
  small := by
    have m := Rat.mul_lt_mul_of_pos_left z.small (box a p).enabled
    rw [Rat.mul_one] at m
    have g := (box a p).last
    have f := (box a p).nonneg
    have k := (w (coefficient T p)).small
    grind
  charged := by
    have h := Rat.mul_pos (box a p).enabled z.charged
    have t := capPos (w := w) p v
    grind
  bounded := by
    have r := Rat.mul_le_mul_of_nonneg_left z.bounded (Rat.le_of_lt (box a p).enabled)
    rw [Rat.mul_one] at r
    have k := (box a p).last
    have c := (box a p).nonneg
    have s := (box a p).starts
    have y := (w (coefficient T p)).small
    grind


def first (a : Sound w) (z : Element T S)
    (before : ∀ t : Element T S, Step.length t < Step.length z → Weight) : Weight := by
  classical
  exact if k : ∃ x, z = original S x then w k.choose else
    let b := (anyForm z).resolve_left k
    inside a b.choose b.choose_spec.choose (before _ b.choose_spec.choose_spec.2.2)

def value (a : Sound w) : Element T S → Weight :=
  (measure Step.length).wf.fix (first a)

theorem unfoldValue (a : Sound w) (z : Element T S) :
    value a z = first a z (fun t _ => value a t) :=
  WellFounded.fix_eq _ _ _

omit [Joins T] in
theorem startCase {g : T → Weight} {k : ∃ x : T, original S y = original S x} :
    g k.choose = g y := congrArg _ (Element.origInject k.choose_spec.symm)

theorem existing (a : Sound w) (y : T) : value a (original S y) = w y := by
  rw [unfoldValue]
  have l : ∃ x : T, original S y = original S x := ⟨y,rfl⟩
  unfold first
  rw [dif_pos l]
  exact startCase (k := l)

theorem decompose {s : S} {f : Element T S} (l : ¬Step.b ≤ f)
    (n : ¬ Step.b ≤ v) (t : letter T p * v = letter T s * f) :
    p = s ∧ v = f := by
  have h := Step.retain (sym p) (sym s) n l t
  have e := Element.symInject h
  subst s
  exact ⟨rfl,Monoid.cancel t⟩

theorem newCase (a : Sound w) (p : S) (n : ¬Step.b ≤ v)
    (b : ∃ s : S, ∃ f, ¬Step.b ≤ f ∧ letter T p * v = letter T s*f ∧
      Step.length f < Step.length (letter T p * v)) :
    inside a b.choose b.choose_spec.choose (value a b.choose_spec.choose) =
      inside a p v (value a v) := by
  have h := decompose b.choose_spec.choose_spec.1 n b.choose_spec.choose_spec.2.1
  rw [←h.2,←h.1]

theorem fresh (a : Sound w) (p : S) (n : ¬Step.b ≤ v) :
    value a (letter T p*v) = inside a p v (value a v) := by
  rw [unfoldValue]
  have k : ¬ ∃ x, letter T p*v = original S x :=
    fun h => (Keeps.notOld ⟨v,n,rfl⟩ (sym p)) h
  unfold first
  rw [dif_neg k]
  exact newCase a p n _


/-- A divisor that has left its first letter can be charged to an old
point in the same interval. -/
theorem exitCost (a : Sound w) (l : z ≤ u)
    (n : ∀ p : S, Keeps (letter T p) z → ¬ Keeps (letter T p) u) :
    ∃ x, z ≤ original S x ∧ original S x ≤ u ∧ (value a z).cost ≤ (w x).cost := by
  rcases anyForm z with ⟨x,rfl⟩|⟨p,v,k,rfl,_⟩
  · exact ⟨x,Order.rfl,l,by rw [existing]; exact Rat.le_refl⟩
  have h : Keeps (letter T p) (letter T p*v) := ⟨v,k,rfl⟩
  obtain ⟨r,e⟩ := exits (sym p) h l (n p h)
  obtain ⟨x,rfl⟩ := e.old
  refine ⟨x,e.above,e.first l (n p h),?_⟩
  rw [fresh a p k]
  change min (cap w p v) _ ≤ _
  rw [capExact (x := x) (p := p) (v := v) e]
  grind

theorem toOld (a : Sound w) (l : z ≤ original S y) :
    ∃ x, z ≤ original S x ∧ x ≤ y ∧ (value a z).cost ≤ (w x).cost := by
  obtain ⟨x,b,c,d⟩ := exitCost a l (fun p _ h => h.notOld (sym p) (old _))
  exact ⟨x,b,originalLE.mp c,d⟩

theorem offLetter (a : Sound w) (u' : Keeps (letter T p) u) (l : z ≤ u)
    (n : ¬Keeps (letter T p) z) :
    ∃ x, z ≤ original S x ∧ below T p x ∧ (value a z).cost ≤ (w x).cost := by
  obtain ⟨x,b,c,d⟩ := exitCost a l (by
    intro q h m
    have e := m.letter (sym _) (sym _) u'
    exact n (e ▸ h))
  exact ⟨x,b,u'.divisor (sym p) (old _) c,d⟩

theorem stays (a : Sound w) (e : EmbedOrder T (Element T S))
    (h : ∀ x, e.run x = original S x) : Lasts e w (value a) := by
  refine ⟨fun x => by rw [h,existing],?_⟩
  intro x y b _ s u t n
  rw [h] at t n
  obtain ⟨g,l,k,m⟩ := toOld a t
  exact Rat.le_trans m (s _ k (fun v => n (trans l (originalLE.mpr v))))

end Probe
end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Probe.stays
