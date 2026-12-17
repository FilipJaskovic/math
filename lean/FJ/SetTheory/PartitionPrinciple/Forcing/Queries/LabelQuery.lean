import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ClauseQuery
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.UniformPowers

/-! Ground queries for single labels and tuples. Membership in an
arbitrary normalized name is a disjunction over marked conditions.
The local positions do not require the binary generic. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D}

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}


namespace LabelQuery
variable {W : Type 1} [Action H W]

def labeled (entry : Above q → W → Query I κ)
    (pos : Above q → W → M → Prop) : Book I κ (Above q) W M where
  allow _ := True
  link s r z w := (entry s z).both (.fact (s ≤ r ∧ z = w))
  stamp r w m := (entry r w).both (.fact (pos r w m))

omit [Action H I] in
theorem labels (entry : Above q → W → Query I κ)
    (pos : Above q → W → M → Prop) (L : Labels J q H Ω W M) (u : Ω)
    (alive : ∀ r w, (entry r w).holds F ↔ (L.items u).has r w)
    (loc : ∀ r (w : {x // (L.items u).has r x}) m,
      pos r w.val m ↔ L.read u r w = m) :
    (labeled entry pos).Correct F L.names u where
  unique a b := Subtype.ext (a.symm.trans b)
  uses _ := trivial
  links s r z w := by
    change ((entry s z).both (.fact (s ≤ r ∧ z = w))).holds F ↔ _
    rw [Query.holds_both,alive,Query.holds]
    constructor
    · rintro ⟨k,e,rfl⟩
      exact ⟨e,⟨z,k⟩,rfl,rfl⟩
    rintro ⟨e,y,k,t⟩
    exact ⟨k.symm ▸ y.property,e,k.trans t.symm⟩
  stamps r w m := by
    change ((entry r w).both (.fact (pos r w m))).holds F ↔ _
    rw [Query.holds_both,alive,Query.holds]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨⟨w,k⟩,rfl,(loc r ⟨w,k⟩ m).mp h⟩
    rintro ⟨x,k,t⟩
    change w = x.val at k
    rw [k]
    exact ⟨x.property,(loc r x m).mpr t⟩

def single (N : Positions J q H M) (entry : Above q → I → Query I κ) :=
  labeled entry fun r w m => ∃ h, N.pos r w h = m

theorem atSingle (N : Positions J q H M) (entry : Above q → I → Query I κ)
    (L : Single J q H Ω) (u : Ω)
    (alive : ∀ r w, (entry r w).holds F ↔ L.atD u r w) :
    (single N entry).Correct F (L.labels N).names u :=
  labels _ _ _ _ alive fun _ w _ =>
    ⟨fun ⟨_,e⟩ => e, fun e => ⟨L.has w.property,e⟩⟩

def seeing (r : D) (x : Value (Marked J κ)) : Query I κ :=
  Query.any (Marked J κ) fun d => (Query.atom d.bits).both (.fact (d.dia = r ∧ x.holds d))

theorem sees_iff (r : D) (x : Value (Marked J κ)) :
    (seeing r x).holds F ↔ Sees F r x := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨k,t⟩ := Query.holds_both.mp h
    exact ⟨d,t.1,k,t.2⟩
  rintro ⟨d,e,k,t⟩
  exact ⟨d,Query.holds_both.mpr ⟨k,e,t⟩⟩

def subset (N : Positions J q H M) (B : Table J κ) :=
  single N fun r i => (seeing r.val (B i)).both (.fact (J.has r.val i))

theorem ofSubset (N : Positions J q H M) (B : Table J κ)
    (sig : Signals H Ω I κ) (e : Supports q B) (u : Ω) :
    (subset N B).Correct (sig.bit u) ((Single.subset N.fix sig e).labels N).names u := by
  apply atSingle
  intro r i
  rw [Query.holds_both,sees_iff,Query.holds]
  exact and_comm


variable {K E : Type 1} (pack : K → (E → M) → M)
  (inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y)

def tagged (N : Positions J q H M) (entry : Above q → I → Prop) :
    Book I κ (Above q) (Packet K E I) M :=
  labeled (fun r w => .fact (∀ i, entry r (w.data i))) fun r w m =>
    ∃ h : ∀ i, J.has r.val (w.data i), pack w.tag (fun i => N.pos r _ (h i)) = m

theorem ofTagged (N : Positions J q H M) (entry : Above q → I → Prop)
    (L : Single J q H Ω) (u : Ω)
    (alive : ∀ r i, entry r i ↔ L.atD u r i) :
    (tagged pack N entry).Correct F (L.tagged N pack inj).names u := by
  apply labels
  · exact fun r w => forall_congr' fun i => alive r (w.data i)
  exact fun _ w _ => ⟨fun ⟨_,e⟩ => e, fun e => ⟨fun i => L.has (w.property i),e⟩⟩

variable (Z : Data J p q H κ M V A full)

def parentBook : Book I κ (Above q) I M :=
  single Z.pos fun r i => .fact (inParents Z r i)

def allBook : Book I κ (Above q) I M :=
  single Z.pos fun r i => .fact (inParents Z r i ∨ inOuter Z r i)

theorem ofParents (u : Ω) :
    (parentBook Z).Correct F (parents Z).names u :=
  atSingle _ _ _ _ fun _ _ => Iff.rfl

theorem ofBoth (u : Ω) :
    (allBook Z).Correct F (top Z.parents Z.pos).names u :=
  atSingle _ _ _ _ fun _ _ => Iff.rfl

theorem ofExtra (k : Double M) (u : Ω) :
    (tagged k.pack Z.pos (inOuter Z)).Correct F (extra Z k).names u :=
  ofTagged _ _ _ _ _ _ fun _ _ => Iff.rfl

theorem ofPower (u : Ω) :
    (tagged pack Z.pos (inParents Z)).Correct F
      ((Z.parents.singles Z.pos.fix).tagged Z.pos pack inj).names u :=
  ofTagged _ _ _ _ _ _ fun _ _ => Iff.rfl

end LabelQuery
end Ground
end
end DiagramForcing
open DiagramForcing.Ground.LabelQuery
#print axioms ofSubset
#print axioms ofPower
