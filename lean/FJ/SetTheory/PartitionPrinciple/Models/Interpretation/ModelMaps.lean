import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelLogic

/-! Every function used here is coded by one set in V. For
intermediate steps we can describe a domain and range by predicates.
The final maps consist entirely of ordered pairs. -/

namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def el (x : V) := fun y : V => y ∈ x

def single (r : V) := ∀ a b c, edge r a b → edge r a c → b = c

def distinct (r : V) := ∀ a b c, edge r a c → edge r b c → a = b

structure Maps (p q : V → Prop) (r : V) : Prop where
  defined : ∀ x, p x ↔ ∃ y, edge r x y
  within : ∀ x y, edge r x y → q y
  unique : single r

structure Injection (p q : V → Prop) (r : V) : Prop extends Maps p q r where
  separates : distinct r

def Onto (q : V → Prop) (r : V) := ∀ y, q y → ∃ x, edge r x y
def embeds (a b : V) := ∃ r, sub r (prod a b) ∧ Injection (el a) (el b) r
def bijects (a b : V) := ∃ r, sub r (prod a b) ∧ Injection (el a) (el b) r ∧ Onto (el b) r
def surjects (a b : V) := ∃ r, sub r (prod a b) ∧ Maps (el a) (el b) r ∧ Onto (el b) r
def PP (V : Type u) [Language V] [Sets V] := ∀ a b : V, surjects a b → embeds b a

variable {p q t : V → Prop} {a b x y r s : V}
omit [Sets V] in
theorem Maps.src (f : Maps p q r) (e : edge r x y) : p x :=
  (f.defined _).mpr ⟨_,e⟩

omit [Sets V] in
theorem Maps.dst (f : Maps p q r) (e : edge r x y) : q y := f.within x y e

omit [Sets V] in
theorem Maps.apply (f : Maps p q r) (e : p x) : ∃ y, edge r x y := (f.defined _).mp e

omit [Sets V] in
theorem Maps.val (f : Maps p q r) {z} (l : edge r x y) (k : edge r x z) : y = z :=
  f.unique _ _ _ l k

omit [Sets V] in
theorem Injection.inj (f : Injection p q r) {z} (l : edge r x z) (k : edge r y z) : x = y :=
  f.separates _ _ _ l k

omit [Sets V] in
theorem Maps.move (f : Maps p q r) (e : ∀ x y, edge r x y ↔ edge s x y) :
    Maps p q s where
  defined x := (f.defined x).trans (exists_congr (e x))
  within x y h := f.dst ((e x y).mpr h)
  unique _ _ _ h k := f.val ((e ..).mpr h) ((e ..).mpr k)

omit [Sets V] in
theorem Injection.move (f : Injection p q r) (e : ∀ x y, edge r x y ↔ edge s x y) :
    Injection p q s :=
  ⟨f.toMaps.move e,fun _ _ _ h k => f.inj ((e ..).mpr h) ((e ..).mpr k)⟩

/-- Separation for a relation known to respect the two bounds. -/
theorem graph {p : V → V → Prop} (a b : V) (h : Defined₂ p)
    (i : ∀ x y, p x y → x ∈ a ∧ y ∈ b) :
    ∃ r : V, sub r (prod a b) ∧ ∀ x y, edge r x y ↔ p x y := by
  obtain ⟨r,k,t⟩ := formTable a b h
  exact ⟨r,k, fun x y => (t x y).trans ⟨fun d => d.2.2,
    fun d => ⟨(i _ _ d).1,(i _ _ d).2,d⟩⟩⟩

theorem Injection.restrict (f : Injection p q r)
    (i : ∀ x, p x → x ∈ a) (j : ∀ x, q x → x ∈ b) :
    ∃ s, sub s (prod a b) ∧ Injection p q s := by
  obtain ⟨s,k,t⟩ := graph a b (p:=edge r) (fun x y => .edge (.param r) x y)
    (fun _ _ h => ⟨i _ (f.src h),j _ (f.dst h)⟩)
  exact ⟨s,k,f.move (fun _ _ => (t ..).symm)⟩

theorem Injection.cleaned (f : Injection (el a) (el b) r) : embeds a b :=
  f.restrict (fun _ h => h) (fun _ h => h)

theorem Injection.compose (f : Injection p q r) (g : Injection q t s)
    (i : ∀ x, p x → x ∈ a) (j : ∀ x, t x → x ∈ b) :
    ∃ m, sub m (prod a b) ∧ Injection p t m := by
  let P x y := ∃ z, edge r x z ∧ edge s z y
  have d : Defined₂ P := fun x y => .ex (.and (.edge (.param _) x.prev .last)
    (.edge (.param _) .last y.prev))
  obtain ⟨m,h,e⟩ := graph a b d (by
    rintro _ _ ⟨_,u,v⟩
    exact ⟨i _ (f.src u),j _ (g.dst v)⟩)
  refine ⟨m,h,⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro x
    constructor
    · intro k
      obtain ⟨z,l⟩ := f.apply k
      obtain ⟨y,w⟩ := g.apply (f.dst l)
      exact ⟨y,(e ..).mpr ⟨_,l,w⟩⟩
    rintro ⟨_,u⟩
    obtain ⟨_,v,_⟩ := (e ..).mp u
    exact f.src v
  · intro _ _ h
    obtain ⟨_,_,v⟩ := (e ..).mp h
    exact g.dst v
  · intro _ _ _ h k
    obtain ⟨_,a,b⟩ := (e ..).mp h
    obtain ⟨_,c,d⟩ := (e ..).mp k
    cases f.val a c
    exact g.val b d
  intro _ _ _ h k
  obtain ⟨_,a,b⟩ := (e ..).mp h
  obtain ⟨_,c,d⟩ := (e ..).mp k
  cases g.inj b d
  exact f.inj a c

end Material
#print axioms Material.Injection.compose
