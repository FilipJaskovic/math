import FJ.SetTheory.PartitionPrinciple.Models.Wide.Colours

/-! Counting possible codes below each condition.  Functionality is
required only on realized arrays. The chain condition bounds the
set of labels which any small list of codes can name. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K


namespace Basis
variable {M T : Type 1} (B : Basis G I K)

def available (Q : B.Trial → M → I → Prop) (c : Bits I K) (n : M) :=
  ∃ d i, c.Extends d ∧ B.onAll d (fun x => Q x n i)

def locally (P : B.Trial → Prop) :=
  ∀ x : B.Trial, P x → ∃ d : Bits I K, d.Read x.val ∧ B.onAll d P

def many (Q : B.Trial → M → I → Prop) (c : Bits I K) :=
  ∃ f : M → I, Function.Injective f ∧
    ∀ a, ∃ d n, c.Extends d ∧ B.onAll d (fun x => Q x n (f a))

def settles (Q : B.Trial → M → I → Prop) :=
  ∀ c : B.Below, ∃ d, c.val.Extends d ∧ B.onAll d (fun x =>
    ∀ n i, Q x n i → ∃ e, d.Extends e ∧ B.onAll e (fun y => Q y n i))

def catalogue (Q : T → B.Trial → M → I → Prop) (E : M → Prop) :=
  ∃ t, ∃ c : B.Below, E = B.available (Q t) c.val

theorem unbounded
    (Q : B.Trial → M → I → Prop)
    (u : ∀ x n i j, Q x n i → Q x n j → i = j)
    (c : B.Below) (a : B.many Q c.val) :
    ¬SmallColour M (Subtype (B.available Q c.val)) := by
  rintro ⟨L,cap,len,more,small⟩
  letI := cap
  let R (n : Subtype (B.available Q c.val)) (i : I) (d : Bits I K) :=
    c.val.Extends d ∧ B.onAll d (fun x => Q x n.val i)
  have t : Bits.Functional R := by
    intro n i j d e p q b
    obtain ⟨l,y,z⟩ := Bits.combine b
    obtain ⟨x,h⟩ := B.hasTrial (c.property.next (p.1.next y))
    exact u x _ i j (p.2 x (y.readBelow h)) (q.2 x (z.readBelow h))
  obtain ⟨f,h,g⟩ := a
  have v (m) : Bits.Values R (f m) := by
    obtain ⟨d,n,b,r⟩ := g m
    exact ⟨⟨n,d,_,b,r⟩,d,b,r⟩
  exact more ((t.bound len small).via
    (fun m => ⟨f m,v m⟩) (fun _ _ e => h (congrArg Subtype.val e)))

def minimal (o : Assemble.WellOrdered M) (colour : M → M)
    (s : M → Prop) (m n : M) :=
  colour n = m ∧ ∀ j, s j → colour j = m → o.le n j

/-- Each request can be met by deciding one label and its least code
of the prescribed colour. The same colouring serves every request. -/
theorem arrange [WideColumns M] [Columns M]
    (ord : Assemble.WellOrdered M) (Q : T → B.Trial → M → I → Prop)
    (u : ∀ t x n i j, Q t x n i → Q t x n j → i = j)
    (z : Size M (Subtype (B.catalogue Q)))
    (o : ∀ t, B.settles (Q t))
    (a : ∀ t (c : B.Below), B.many (Q t) c.val) :
    ∃ colour : M → M, ∀ t (c : B.Below) m, ∃ d n i, c.val.Extends d ∧
      B.onAll d (fun x => Q t x n i ∧
        minimal ord colour (fun j => ∃ l, Q t x j l) m n) := by
  have big (E : Subtype (B.catalogue Q)) : ¬SmallColour M (Subtype E.val) := by
    obtain ⟨t,c,y⟩ := E.property
    rw [y]
    exact B.unbounded _ (u t) _ (a t c)
  obtain ⟨f,g⟩ := WideColumns.spread z Subtype.val big
  refine ⟨f,fun t c m => ?_⟩
  obtain ⟨n,⟨⟨d,i,b,r⟩,h⟩,k⟩ := ord.least
    (fun n => B.available (Q t) c.val n ∧ f n = m) (g ⟨_,t,c,rfl⟩ m)
  obtain ⟨e,p,j⟩ := o t ⟨d,c.property.next b⟩
  refine ⟨e,n,i,b.next p,fun v read => ⟨r v (p.readBelow read),h,?_⟩⟩
  rintro a ⟨l,z⟩ e'
  obtain ⟨y,t',u⟩ := j v read a l z
  exact k a ⟨⟨_,l,(b.next p).next t',u⟩,e'⟩

end Basis

end
end DiagramForcing
