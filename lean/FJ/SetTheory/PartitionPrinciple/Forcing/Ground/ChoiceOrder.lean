import Std

/-! A wellorder of any ground alphabet, using only ordinary classical
choice. Take the sets generated from the empty set by adjoining a
chosen unused point and by arbitrary unions. -/
namespace DiagramStage.Construction
noncomputable section
universe u
variable {A B C D : Type u}


namespace Zermelo

def incl (s t : A → Prop) := ∀ ⦃a⦄, s a → t a

theorem same {s t : A → Prop} (h : incl s t) (k : incl t s) : s = t :=
  funext fun _ => propext ⟨fun a => h a,fun b => k b⟩

def step (s : A → Prop) (a : A) : Prop :=
  s a ∨ ∃ h : ∃ x, ¬s x, Classical.choose h = a

theorem before (s : A → Prop) : incl s (step s) := fun _ h => .inl h

theorem nextUnique (s : A → Prop) {a b} (y : step s a) (x : ¬s a)
    (z : step s b) (w : ¬s b) : a = b := by
  obtain ⟨_,rfl⟩ := y.resolve_left x
  obtain ⟨_,rfl⟩ := z.resolve_left w
  rfl

inductive Stage : (A → Prop) → Prop
  | empty : Stage (fun _ => False)
  | next {s} : Stage s → Stage (step s)
  | union (f : (A → Prop) → Prop) : (∀ t, f t → Stage t) →
      Stage (fun a => ∃ t, f t ∧ t a)

def closed (s : A → Prop) :=
  ∀ t, Stage t → incl t s → ¬incl s t → incl (step t) s

/-- No stage ends strictly between s and its next step. -/
theorem split {s t : A → Prop} (h : closed s) (k : Stage t) :
    incl t s ∨ incl (step s) t := by
  induction k with
  | empty => exact .inl fun _ ha => ha.elim
  | @next u p ih =>
    rcases ih with l|l
    · by_cases e : incl s u
      · obtain rfl := same e l
        exact .inr fun _ x => x
      exact .inl (h u p l e)
    exact .inr fun _ a => before _ (l a)
  | union f _ ih =>
    by_cases b : ∃ t, f t ∧ incl (step s) t
    · obtain ⟨t,v,w⟩ := b
      exact .inr fun _ a => ⟨t,v,w a⟩
    refine .inl ?_
    rintro a ⟨u,v,x⟩
    exact ((ih u v).resolve_right (fun e => b ⟨u,v,e⟩)) x

theorem every {s : A → Prop} (h : Stage s) : closed s := by
  induction h with
  | empty => exact fun _ _ _ k => (k (fun _ x => x.elim)).elim
  | @next s _ ih =>
    intro t ht l b
    have m := (split ih ht).resolve_right b
    by_cases a : incl s t
    · obtain rfl := same a m
      exact fun _ x => x
    exact fun _ z => before _ (ih t ht m a z)
  | union f _ ih =>
    intro t ht _ k
    have w : ∃ u, f u ∧ ¬incl u t := by
      apply Classical.byContradiction
      intro e
      apply k
      rintro a ⟨u,v,x⟩
      exact Classical.byContradiction fun l => e ⟨u,v,fun y => l (y x)⟩
    obtain ⟨u,v,z⟩ := w
    have b := (split (ih u v) ht).resolve_right (fun e => z fun _ x => e (before _ x))
    exact fun _ x => ⟨u,v,ih u v t ht b z x⟩


theorem total (a : A) : ∃ t, Stage t ∧ t a := by
  let u := fun a : A => ∃ t, Stage t ∧ t a
  have h : Stage u := Stage.union Stage (fun _ k => k)
  apply Classical.byContradiction
  intro k
  have e : ∃ x, ¬u x := ⟨a,k⟩
  exact Classical.choose_spec e ⟨step u, h.next, .inr ⟨e,rfl⟩⟩

theorem introduces (f : A → Prop) {s : A → Prop} (p : Stage s) (e : ∃ x, f x ∧ s x) :
    ∃ t, Stage t ∧ (∀ x, f x → ¬t x) ∧ ∃ x, f x ∧ step t x := by
  induction p with
  | empty => exact (e.choose_spec.2).elim
  | @next t ht ih =>
    by_cases k : ∃ x, f x ∧ t x
    · exact ih k
    exact ⟨t,ht,fun x a b => k ⟨x,a,b⟩,e⟩
  | union g _ ih =>
    obtain ⟨x,a,t,b,c⟩ := e
    exact ih t b ⟨x,a,c⟩

def earlier (a b : A) := ∃ t, Stage t ∧ t a ∧ ¬t b

theorem line (a b : A) : earlier a b ∨ a = b ∨ earlier b a := by
  obtain ⟨s,h,u⟩ := total a
  obtain ⟨t,k,l,x,y,z⟩ := introduces (fun x => x = a ∨ x = b) h ⟨a,.inl rfl,u⟩
  have na := l a (.inl rfl)
  have nb := l b (.inr rfl)
  rcases y with rfl|rfl
  · by_cases r : step t b
    · exact .inr (.inl (nextUnique _ z na r nb))
    exact .inl ⟨_,k.next,z,r⟩
  by_cases r : step t a
  · exact .inr (.inl (nextUnique _ r na z nb))
  exact .inr (.inr ⟨_,k.next,z,r⟩)

theorem trans {a b c : A} (h : earlier a b) (k : earlier b c) : earlier a c := by
  obtain ⟨s,p,v,w⟩ := h
  obtain ⟨t,q,i,j⟩ := k
  have l := (split (every p) q).resolve_left (fun e => w (e i))
  exact ⟨t,q,l (before _ v),j⟩

theorem irrefl (a : A) : ¬earlier a a := fun ⟨_,_,v,w⟩ => w v

theorem first (f : A → Prop) (e : ∃ x, f x) :
    ∃ x, f x ∧ ∀ y, earlier y x → ¬f y := by
  obtain ⟨a,u⟩ := e
  obtain ⟨s,p,w⟩ := total a
  obtain ⟨t,q,i,x,v,b⟩ := introduces f p ⟨a,u,w⟩
  refine ⟨x,v,?_⟩
  rintro y ⟨r,l,m,n⟩ h
  rcases split (every q) l with k|k
  · exact i y h (k m)
  exact n (k b)

theorem wf : WellFounded (@earlier A) := by
  constructor
  intro x
  apply Classical.byContradiction
  intro no
  obtain ⟨a,u,v⟩ := first (fun x => ¬Acc earlier x) ⟨x,no⟩
  exact u (.intro _ (fun y h => Classical.byContradiction (v y h)))

end Zermelo
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Zermelo.wf
