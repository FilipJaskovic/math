import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedParent

/-! Count binary tests by bounding the branching at each node
of the well-founded syntax. We count images of subqueries directly,
since the universe of all queries is larger than the code type. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open DiagramStage.Construction CountableGround.Closure
noncomputable section
variable {M I κ A X : Type 1}

def Small (M : Type 1) (P : X → Prop) := Size M (Subtype P)

namespace Small
variable {P Q : X → Prop} [Capacity M]

theorem single (a : X) : Small M (fun x => x = a) :=
  Size.nat.via (fun _ => 0) (fun ⟨_,h⟩ ⟨_,v⟩ _ => Subtype.ext (h.trans v.symm))

omit [Capacity M] in
theorem under (u : Small M P) (h : ∀ x, Q x → P x) : Small M Q := Size.less u h

theorem void : Small M (fun _ : X => False) :=
  Size.nat.via (fun _ => 0) (fun u => u.property.elim)

theorem either (u : Small M P) (v : Small M Q) : Small M (fun x => P x ∨ Q x) :=
  Size.either u v

theorem any {T : A → X → Prop} (s : Size M A) (u : ∀ i, Small M (T i)) :
    Small M (fun x => ∃ i, T i x) := by
  apply (s.pair (B:=fun i => Subtype (T i)) u).image
    (fun i => ⟨i.2.val,i.1,i.2.property⟩)
  rintro ⟨x,i,h⟩
  exact ⟨⟨i,x,h⟩,rfl⟩

theorem restrict {p : A → Prop} {T : A → X → Prop} (s : Size M (Subtype p))
    (u : ∀ i, p i → Small M (T i)) : Small M (fun x => ∃ i, p i ∧ T i x) := by
  have h := any (T:=fun i => T i.val) s (fun i => u i.val i.property)
  exact h.under fun _ ⟨i,v,t⟩ => ⟨⟨i,v⟩,t⟩
end Small

namespace Query
def Short (M : Type 1) : Query I κ → Prop
  | atom _ => True
  | fact _ => True
  | neg t => Short M t
  | any A u => Size M A ∧ ∀ i, Short M (u i)

namespace Short
variable {r t : Query I κ}
theorem atom {c : Bits I κ} : Short M (Query.atom c) := trivial
theorem fact {p : Prop} : Short M (I:=I) (κ:=κ) (Query.fact p) := trivial
theorem neg (h : Short M t) : Short M t.neg := h
theorem any {u : A → Query I κ} (s : Size M A) (h : ∀ i, Short M (u i)) :
    Short M (Query.any A u) := ⟨s,h⟩

theorem all {u : A → Query I κ} (s : Size M A) (h : ∀ i, Short M (u i)) :
    Short M (Query.all A u) := (any s (fun i => (h i).neg)).neg

variable [Capacity M]

theorem everyNat {u : Nat → Query I κ} (h : ∀ i, Short M (u i)) :
    Short M (Query.everyNat u) :=
  all (Size.nat.via ULift.down (by rintro ⟨i⟩ ⟨j⟩ e; exact congrArg ULift.up e))
    (fun i => h i.down)

theorem both (h : Short M r) (v : Short M t) : Short M (r.both t) := by
  apply all (Size.nat.under oneBit)
  rintro (_|_)
  · exact v
  exact h

theorem either (h : Short M r) (v : Short M t) : Short M (r.either t) := by
  apply any (Size.nat.under oneBit)
  rintro (_|_)
  · exact v
  exact h

theorem agrees (h : Short M t) {p : Prop} : Short M (t.agrees p) :=
  (h.neg.either fact).both (h.either fact)

theorem first {o : Assemble.WellOrdered A} {f : A → Query I κ}
    (s : Size M A) (h : ∀ i, Short M (f i)) {x : A} :
    Short M (Query.first o f x) :=
  (h x).both (all s (fun i => (h i).neg.either fact))

theorem asks {P : Query I κ → X → Prop}
    (u : Short M t) (e : ∀ v, Small M (P v)) :
    Small M (fun x => ∃ v, t.asks v ∧ P v x) := by
  induction t with
  | atom | fact => exact Small.void.under fun _ ⟨_,h,_⟩ => h
  | neg t ih =>
    apply ((e t).either (ih u)).under
    rintro x ⟨v,h,b⟩
    rcases h with rfl|d
    · exact .inl b
    exact .inr ⟨v,d,b⟩
  | any A f ih =>
    have ⟨s,b⟩ := u
    apply (Small.any (T:=fun i x => ∃ v, (f i).asks v ∧ P v x) s
      (fun i => ih i (b i))).under
    rintro x ⟨v,h,t⟩
    obtain ⟨i,c⟩ := h
    exact ⟨i,v,c,t⟩
end Short
end Query
end
end DiagramForcing
#print axioms DiagramForcing.Query.Short.asks
