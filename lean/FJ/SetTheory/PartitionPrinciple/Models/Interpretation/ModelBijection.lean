import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPartial

/-! Cantor–Bernstein with internal graphs. Form the intersection
of the model's closed subsets of X by a first-order definition. The
only extra logical hypothesis is bivalence of the membership relation. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def Bivalent (V : Type u) [Language V] := ∀ a b : V, a ∈ b ∨ a ∉ b

namespace Bernstein
variable {X Y f g A C x y : V}

def step (X f g A x : V) :=
  x ∈ X ∧ ∀ y, edge g y x → ∃ z, z ∈ A ∧ edge f z y

def closed (X f g A : V) := ∀ x, step X f g A x → x ∈ A

omit [Sets V] in
theorem stepDef (X f g : V) : Defined₂ (step X f g) :=
  fun a x => .and (.mem x (.param _))
    (.all (.imp (.edge (.param _) .last x.prev) (.ex
      (.and (.mem .last a.prev.prev) (.edge (.param _) .last Term.last.prev)))))

omit [Sets V] in
theorem monotone (i : sub A C) (h : step X f g A x) : step X f g C x := by
  refine ⟨h.1,?_⟩
  intro y e
  obtain ⟨z,m,u⟩ := h.2 y e
  exact ⟨z,i _ m,u⟩

theorem fixed (X f g : V) : ∃ S, ∀ x, x ∈ S ↔ step X f g S x := by
  have cl : Defined (closed X f g) := fun a =>
    .all (.imp (stepDef X f g a.prev .last) (.mem .last a.prev))
  let P x := ∀ a, a ∈ power X → closed X f g a → x ∈ a
  have dp : Defined P := fun x => .all (.imp (.mem .last (.param _))
    (.imp (cl .last) (.mem x.prev .last)))
  obtain ⟨S,sm⟩ := formSet X dp
  have min : ∀ a, sub a X → closed X f g a → sub S a :=
    fun a b c _ m => ((sm _).mp m).2 a (power_mem.mpr b) c
  have cs : closed X f g S := fun x h =>
    (sm x).mpr ⟨h.1,fun a u c => c _ (monotone (min a (power_mem.mp u) c) h)⟩
  obtain ⟨T,tm⟩ := formSet X (p:=step X f g S) (fun x => stepDef X f g (.param S) x)
  have lower : sub T S := fun _ k => cs _ ((tm _).mp k).2
  have ct : closed X f g T :=
    fun x h => (tm x).mpr ⟨h.1,monotone lower h⟩
  have st := min T (fun _ k => ((tm _).mp k).1) ct
  exact ⟨S,fun _ => ⟨fun m => ((tm _).mp (st _ m)).2,cs _⟩⟩

theorem bijection (em : Bivalent V) (i : Injection (el X) (el Y) f)
    (j : Injection (el Y) (el X) g) : bijects X Y := by
  obtain ⟨S,h⟩ := fixed X f g
  have inside : ∀ x y z, edge g y x → edge f z y → z ∈ S → x ∈ S := by
    intro x y z a b c
    refine (h _).mpr ⟨j.dst a,?_⟩
    intro t v
    cases j.inj v a
    exact ⟨z,c,b⟩
  obtain ⟨R,k⟩ := formSet X (defined_ran g)
  have outside : ∀ x, x ∈ X → x ∉ S → ran g x := by
    intro x m n
    rcases em x R with l|l
    · exact ((k _).mp l).2
    exact False.elim (n ((h x).mpr
      ⟨m,fun y v => False.elim (l ((k x).mpr ⟨m,y,v⟩))⟩))
  let P x y := (x ∈ S ∧ edge f x y) ∨ (x ∉ S ∧ edge g y x)
  have dp : Defined₂ P := fun x y => .or
    (.and (.mem x (.param _)) (.edge (.param _) x y))
    (.and (.neg (.mem x (.param _))) (.edge (.param _) y x))
  have within : ∀ x y, P x y → x ∈ X ∧ y ∈ Y := by
    rintro _ _ (⟨_,e⟩|⟨_,e⟩)
    · exact ⟨i.src e,i.dst e⟩
    exact ⟨j.dst e,j.src e⟩
  obtain ⟨r,b,v⟩ := graph X Y dp within
  refine ⟨r,b,⟨⟨?_,fun _ _ e => (within _ _ ((v ..).mp e)).2,?_⟩,?_⟩,?_⟩
  · intro x
    constructor
    · intro m
      rcases em x S with s|s
      · obtain ⟨y,e⟩ := i.apply m
        exact ⟨y,(v ..).mpr (.inl ⟨s,e⟩)⟩
      obtain ⟨y,e⟩ := outside x m s
      exact ⟨y,(v ..).mpr (.inr ⟨s,e⟩)⟩
    rintro ⟨_,e⟩
    exact (within _ _ ((v ..).mp e)).1
  · intro _ _ _ e e'
    rcases (v ..).mp e with ⟨m,u⟩|⟨m,u⟩ <;>
      rcases (v ..).mp e' with ⟨n,w⟩|⟨n,w⟩
    · exact i.val u w
    · exact False.elim (n m)
    · exact False.elim (m n)
    exact j.inj u w
  · intro _ _ _ e e'
    rcases (v ..).mp e with ⟨m,u⟩|⟨m,u⟩ <;>
      rcases (v ..).mp e' with ⟨n,w⟩|⟨n,w⟩
    · exact i.inj u w
    · exact False.elim (n (inside _ _ _ w u m))
    · exact False.elim (m (inside _ _ _ u w n))
    exact j.val u w
  intro y m
  obtain ⟨x,z⟩ := j.apply m
  rcases em x S with c|c
  · obtain ⟨a,l,t⟩ := ((h x).mp c).2 y z
    exact ⟨a,(v ..).mpr (.inl ⟨l,t⟩)⟩
  exact ⟨x,(v ..).mpr (.inr ⟨c,z⟩)⟩

end Bernstein

theorem cantorBernstein {X Y : V} (em : Bivalent V)
    (a : embeds X Y) (b : embeds Y X) : bijects X Y := by
  obtain ⟨_,_,i⟩ := a
  obtain ⟨_,_,j⟩ := b
  exact Bernstein.bijection em i j

end Material
#print axioms Material.cantorBernstein
