import Std

/-! Elementary size bounds used to enumerate requests. The indexing
alphabet can store countable sequences and small subsets of itself.
All selections in these bounds take place in the choice ground. -/
namespace DiagramStage.Construction
noncomputable section

universe u v w x y
variable {M : Type u} {A : Type v} {B : Type w} {C : Type x} {L : Type y}

/-- There is an injection of A into M. -/
def Size (M : Type u) (A : Type v) := ∃ f : A → M, Function.Injective f

/-- Small enough for a single condition. The test makes sense at
every universe level, but the witnessing type belongs to Type 0. -/
def Tiny (A : Type v) := ∃ J : Type, Size J A

abbrev Pool (A : Type v) := {p : A → Prop // Tiny (Subtype p)}

class Capacity (M : Type u) : Prop where
  numbers : Size M Nat
  streams : Size M (Nat → M)
  room : ¬Tiny M → ∀ J : Type, Size M J
  pool : ¬Tiny M → Size M (Pool M)

namespace Size

theorem same (M : Type u) : Size M M := ⟨id,fun _ _ h => h⟩

theorem via (b : Size M B) (f : A → B) (h : Function.Injective f) : Size M A := by
  obtain ⟨g,k⟩ := b
  exact ⟨g ∘ f,fun _ _ e => h (k e)⟩

theorem under (b : Size M B) (a : Size B A) : Size M A :=
  let ⟨f,h⟩ := a
  b.via f h

theorem image (b : Size M B) (f : B → A) (h : ∀ a, ∃ y, f y = a) : Size M A := by
  apply b.via (fun a => Classical.choose (h a))
  intro a c e
  exact (Classical.choose_spec (h a)).symm.trans
    ((congrArg f e).trans (Classical.choose_spec (h c)))

theorem sub (b : Size M B) (p : B → Prop) : Size M (Subtype p) :=
  b.via Subtype.val (fun _ _ h => Subtype.ext h)

theorem quotient (b : Size M B) (r : Setoid B) : Size M (Quotient r) :=
  b.image (Quotient.mk r) (fun y => Quotient.exists_rep y)

end Size

namespace Tiny

theorem base (J : Type) : Tiny J := ⟨J,Size.same J⟩

theorem under (a : Tiny B) (s : Size B A) : Tiny A :=
  let ⟨J,u⟩ := a
  ⟨J,u.under s⟩

theorem via (a : Tiny B) (f : A → B) (t : Function.Injective f) : Tiny A :=
  a.under ⟨f,t⟩

theorem image (a : Tiny B) (f : B → A) (h : ∀ x, ∃ y, f y = x) : Tiny A :=
  a.under ((Size.same _).image f h)

theorem sub (a : Tiny B) (p : B → Prop) : Tiny (Subtype p) :=
  a.under ((Size.same _).sub p)

theorem prod (a : Tiny A) (b : Tiny B) : Tiny (A × B) := by
  obtain ⟨J,f,h⟩ := a
  obtain ⟨K,g,k⟩ := b
  exact ⟨J × K,fun z => (f z.1,g z.2),fun _ _ e =>
    Prod.ext (h (Prod.mk.inj e).1) (k (Prod.mk.inj e).2)⟩

theorem option (a : Tiny A) : Tiny (Option A) := by
  obtain ⟨J,f,h⟩ := a
  refine ⟨Option J,Option.map f,?_⟩
  rintro (_|x) (_|y) e
  · rfl
  · contradiction
  · contradiction
  exact congrArg some (h (Option.some.inj e))

theorem functions (a : Tiny A) (b : Tiny B) : Tiny (A → B) := by
  classical
  obtain ⟨J,f,h⟩ := a
  obtain ⟨K,g,k⟩ := b
  let put (t : A → B) (j : J) :=
    if m : ∃ i, f i = j then some (g (t (Classical.choose m))) else none
  have get (t : A → B) (i : A) : put t (f i) = some (g (t i)) := by
    have m : ∃ i', f i' = f i := ⟨i,rfl⟩
    simp only [put,dif_pos m,h (Classical.choose_spec m)]
  refine ⟨J → Option K,put,?_⟩
  intro s t e
  exact funext fun i => k (Option.some.inj ((get _ _).symm.trans
    ((congrFun e (f i)).trans (get _ _))))

theorem indexed {X : A → Type w} (a : Tiny A) (q : ∀ i, Tiny (X i)) :
    Tiny (Σ i, X i) := by
  classical
  obtain ⟨J,f,h⟩ := a
  let K (j : J) := if m : ∃ i, f i = j then Classical.choose (q (Classical.choose m)) else Unit
  have small (i : A) : Size (K (f i)) (X i) := by
    have t : ∃ i', f i' = f i := ⟨i,rfl⟩
    simp only [K,dif_pos t,h (Classical.choose_spec t)]
    exact Classical.choose_spec (q i)
  refine ⟨Σ j, K j, fun z => ⟨f z.1,Classical.choose (small z.1) z.2⟩,?_⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have a : i = j := h (congrArg Sigma.fst e)
  subst j
  have b := eq_of_heq (Sigma.mk.inj e).2
  exact congrArg (Sigma.mk i) (Classical.choose_spec (small i) b)

theorem fits [Capacity M] (a : Tiny A) (n : ¬Tiny M) : Size M A :=
  let ⟨J,t⟩ := a
  (Capacity.room n J).under t

end Tiny

namespace Size

theorem mapPool (a : Size B A) : Size (Pool B) (Pool A) := by
  obtain ⟨f,h⟩ := a
  let p (s : Pool A) (b : B) := ∃ x : Subtype s.val, f x.val = b
  have m (s : Pool A) : Tiny (Subtype (p s)) := by
    refine s.property.image (fun x => ⟨f x.val,x,rfl⟩) ?_
    rintro ⟨b,x,rfl⟩
    exact ⟨x,rfl⟩
  have get (s : Pool A) (i : A) : p s (f i) ↔ s.val i := by
    constructor
    · rintro ⟨x,e⟩
      exact h e ▸ x.property
    exact fun v => ⟨⟨i,v⟩,rfl⟩
  refine ⟨fun s => ⟨p s,m s⟩,?_⟩
  intro s t e
  have l : p s = p t := congrArg Subtype.val e
  exact Subtype.ext (funext fun i => propext (by rw [← get,← get,l]))

variable [Capacity M]

theorem pools (a : Size M A) (n : ¬Tiny M) : Size M (Pool A) :=
  (Capacity.pool n).under a.mapPool


theorem prod (a : Size M A) (b : Size M B) : Size M (A × B) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine (Capacity.streams (M := M)).via (fun x i => if i = 0 then f x.1 else g x.2) ?_
  intro x y e
  exact Prod.ext (h (congrFun e 0)) (k (congrFun e 1))

theorem pair (a : Size M A) {B : A → Type w} (b : ∀ i, Size M (B i)) :
    Size M (Σ i, B i) := by
  apply (a.prod (same M)).via (fun t => (t.1,Classical.choose (b t.1) t.2))
  rintro ⟨x,u⟩ ⟨y,v⟩ h
  have p : x = y := (Prod.mk.inj h).1
  subst y
  exact congrArg (Sigma.mk x) (Classical.choose_spec (b x) (Prod.mk.inj h).2)

theorem nat : Size M Nat := Capacity.numbers
theorem bool : Size M Bool := (nat (M:=M)).via (fun b => if b then 0 else 1)
  (by rintro (_|_) (_|_) <;> decide)
theorem prop : Size M Prop := by
  classical
  apply (bool (M:=M)).via (fun p => decide p)
  intro p q h
  apply propext
  exact ⟨fun a => of_decide_eq_true (h.symm.trans (decide_eq_true a)),
    fun a => of_decide_eq_true (h.trans (decide_eq_true a))⟩

theorem sum (a : Size M A) (b : Size M B) : Size M (A ⊕ B) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ((bool (M:=M)).prod (same M)).via (Sum.elim (fun x => (false,f x)) (fun x => (true,g x))) ?_
  rintro (x|x) (y|y) <;> simp only [Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,reduceCtorEq,
    false_and,true_and,Sum.inl.injEq,Sum.inr.injEq]
  · exact fun e => h e
  · exact id
  · exact id
  · exact fun e => k e


theorem option (a : Size M A) : Size M (Option A) :=
  (a.sum nat).image (Sum.elim some (fun _ => none))
    (by rintro (_|x); exact ⟨.inr 0,rfl⟩; exact ⟨.inl x,rfl⟩)

theorem seq (a : Size M A) : Size M (Nat → A) := by
  obtain ⟨f,h⟩ := a
  apply (Capacity.streams (M:=M)).via (fun x => f ∘ x)
  exact fun x y e => funext fun i => h (congrFun e i)

theorem family (a : Size M A) (short : Size Nat L) : Size M (L → A) := by
  classical
  obtain ⟨k,u⟩ := short
  let put (f : L → A) (i : Nat) : Option A :=
    if h : ∃ j, k j = i then some (f (Classical.choose h)) else none
  have clear (f : L → A) (i : L) : put f (k i) = some (f i) := by
    have e : ∃ j, k j = k i := ⟨i,rfl⟩
    simp only [put,dif_pos e,u (Classical.choose_spec e)]
  apply a.option.seq.via put
  intro f g h
  exact funext fun i => Option.some.inj ((clear _ _).symm.trans
    ((congrFun h (k i)).trans (clear _ _)))

theorem list (a : Size M A) : Size M (List A) :=
  a.option.seq.via (fun l n => l[n]?) (by
    intro x y h
    exact List.ext_getElem? (fun i => congrFun h i))

theorem words (a : Size M A) (b : Size M B) (leaf : A → C)
    (add : C → B → C) (gen : ∀ x, ∃ a l, (l : List B).foldl add (leaf a) = x) :
    Size M C :=
  (a.prod b.list).image (fun t => t.2.foldl add (leaf t.1)) (by
    intro x
    obtain ⟨u,v,h⟩ := gen x
    exact ⟨(u,v),h⟩)

end Size
end
end DiagramStage.Construction
