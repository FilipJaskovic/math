import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelReadRows

/-! A tag and a one-entry function are used in the forcing name
for two copies. Convert that domain to the simple tagged pairs
used in the internal quotient proof. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]

variable [Pairing V] {a b c o d j : V}

def wrap (c a x : V) := pair a (Pairing.two (pair c x) (pair c x))
def wrapped (a b c o z : V) :=
  ∃ x, x ∈ o ∧ (z = wrap c a x ∨ z = wrap c b x)

theorem wrapDef {Γ : Type u} {ρ : Vars V Γ} {f g h : Γ → V}
    (c j : V) (u : Term ρ f) (v : Term ρ g) (w : Term ρ h) :
    Formula ρ (fun z => edge j (wrap c (f z) (g z)) (h z)) := by
  let Q z := ∃ t, (∀ y, y ∈ t ↔ y = pair c (g z)) ∧ edge j (pair (f z) t) (h z)
  have r : Formula ρ Q := .ex (.and
    (.all (.iff (.mem .last Term.last.prev) (.eq .last (.pair (.param c) v.prev.prev))))
    (.edge (.param j) (.pair u.prev .last) w.prev))
  apply r.change
  intro z
  constructor
  · rintro ⟨t,s,e⟩
    have eq : t = Pairing.two (pair c (g z)) (pair c (g z)) :=
      Sets.ext fun _ => (s _).trans
        (Iff.trans ⟨Or.inl,fun e => e.elim id id⟩ Pairing.mem.symm)
    cases eq
    exact e
  exact fun e => ⟨_,fun _ => Pairing.mem.trans ⟨fun t => t.elim id id, Or.inl⟩,e⟩

omit [Sets V] in
theorem wrap_inj {a x b y : V} (k : wrap c a x = wrap c b y) : a = b ∧ x = y := by
  obtain ⟨h,e⟩ := pair_eq k
  have m : pair c x ∈ Pairing.two (pair c x) (pair c x) := Pairing.mem.mpr (.inl rfl)
  rw [e] at m
  exact ⟨h,(pair_eq ((Pairing.mem.mp m).elim id id)).2⟩

theorem unwrap (k : Injection (wrapped a b c o) (el d) j) :
    ∃ l, Injection (copies a b o) (el d) l := by
  let Q p z := ∃ t x, (t = a ∨ t = b) ∧ x ∈ o ∧ p = pair t x ∧ edge j (wrap c t x) z
  have defQ : Defined₂ Q := fun p z => .ex (.ex (.and
    (.or (.eq Term.last.prev (.param a)) (.eq Term.last.prev (.param b)))
    (.and (.mem .last (.param o)) (.and (.eq p.prev.prev (.pair Term.last.prev .last))
      (wrapDef c j Term.last.prev .last z.prev.prev)))))
  obtain ⟨l,_,g⟩ := graph (prod (Pairing.two a b) o) d defQ (by
    rintro _ _ ⟨_,_,w,x,rfl,v⟩
    exact ⟨product.mpr ⟨Pairing.mem.mpr w,x⟩,k.dst v⟩)
  refine ⟨l,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro p
    constructor
    · rintro ⟨x,e,rfl|rfl⟩
      · obtain ⟨y,h⟩ := k.apply (x:=wrap c a x) ⟨x,e,.inl rfl⟩
        exact ⟨y,(g ..).mpr ⟨_,_,.inl rfl,e,rfl,h⟩⟩
      obtain ⟨y,h⟩ := k.apply (x:=wrap c b x) ⟨x,e,.inr rfl⟩
      exact ⟨y,(g ..).mpr ⟨_,_,.inr rfl,e,rfl,h⟩⟩
    rintro ⟨y,r⟩
    obtain ⟨t,x,w,e,rfl,_⟩ := (g ..).mp r
    exact ⟨x,e,w.imp (fun s => congrArg (fun i => pair i x) s)
      (fun s => congrArg (fun i => pair i x) s)⟩
  · intro _ _ r
    obtain ⟨_,_,_,_,_,e⟩ := (g ..).mp r
    exact k.dst e
  · intro _ _ _ r v
    obtain ⟨_,_,_,_,rfl,e⟩ := (g ..).mp r
    obtain ⟨_,_,_,_,h,w⟩ := (g ..).mp v
    obtain ⟨rfl,rfl⟩ := pair_eq h
    exact k.val e w
  intro _ _ _ r v
  obtain ⟨_,_,_,_,rfl,e⟩ := (g ..).mp r
  obtain ⟨_,_,_,_,rfl,w⟩ := (g ..).mp v
  obtain ⟨rfl,rfl⟩ := wrap_inj (k.inj e w)
  rfl

end Material
#print axioms Material.unwrap
