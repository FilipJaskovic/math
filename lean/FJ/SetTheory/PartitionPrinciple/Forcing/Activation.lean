import FJ.SetTheory.PartitionPrinciple.Forcing.Resolve

/-! Activation over a fixed placement. If the copies meet pairwise only
there, any small binary condition misses some copy off that placement.
This verifies the required density, and separates it from the statement
that the array meets the resulting ground dense sets. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {K L : Type 1}

namespace Bits

variable {c d : Bits I κ}

def Agree (c d : Bits I κ) := ∀ {i k v w}, c.bit i k v → d.bit i k w → v = w

theorem combine (h : c.Agree d) : ∃ e, c.Extends e ∧ d.Extends e := by
  let a : Bits I κ :=
    { bit := fun i k v => c.bit i k v ∨ d.bit i k v
      clear := by
        rintro i k v w (l|l) (r|r)
        · exact c.clear l r
        · exact h l r
        · exact (h r l).symm
        · exact d.clear l r
      thin := c.thin.union d.thin }
  exact ⟨a,fun _ _ _ => Or.inl,fun _ _ _ => Or.inr⟩

/-- A small condition cannot meet a non-small family of disjoint remainders. -/
theorem misses (large : DiagramForcing.Ample κ K) (c : Bits I κ)
    (U : K → I → Prop) (apart : ∀ x y i, U x i → U y i → x = y) :
    ∃ x, ∀ i k b, c.bit i k b → ¬ U x i := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨_,z,f,v⟩ := c.thin
  have hits : ∀ x, ∃ n, ∃ i k, f n = some (i,k) ∧ U x i := by
    intro x
    apply Classical.byContradiction
    intro h
    apply fail
    refine ⟨x,?_⟩
    intro i k b e u
    obtain ⟨n,g⟩ := v i k b e
    exact h ⟨n,i,k,g,u⟩
  apply large z (fun x => Classical.choose (hits x))
  intro x y e
  obtain ⟨i,k,u,h⟩ := Classical.choose_spec (hits x)
  obtain ⟨j,l,w,g⟩ := Classical.choose_spec (hits y)
  dsimp only at e
  rw [e,w] at u
  have hi := (Prod.mk.inj (Option.some.inj u)).1
  exact apart _ _ _ h (hi ▸ g)

end Bits

namespace Ground

structure Copies (J : Ground D I G) (K : Type 1) (r t : D) where
  perm : K → G
  root : r ≤ t
  fixed : ∀ i, J.Fix r (perm i)
  apart : ∀ i j, i ≠ j → J.Separated r (perm i • t) (perm j • t)

namespace Copies
variable {r : D} {t : Marked J κ} (B : Copies J K r t.dia)

def starts (B : Copies J K r t.dia) (d : Bits I κ) := ∃ x, ((B.perm x • t).bits).Extends d

theorem atRoot {g : G} (h : J.Fix r g) (i : I) (u : J.has r i)
    (k : κ) (v : Bool) (e : (g • t).bit i k v) :
    (Marked.restrict t (Marked.bare J κ r)).bit i k v := by
  refine ⟨u,?_⟩
  change t.bit (Inv.inv g • i) k v at e
  rwa [h.inv _ u] at e

theorem dense (large : DiagramForcing.Ample κ K) :
    (Marked.restrict t (Marked.bare J κ r)).bits.Dense B.starts := by
  let U x i := J.has (B.perm x • t.dia) i ∧ ¬ J.has r i
  have sep : ∀ x y i, U x i → U y i → x = y := by
    intro x y i a b
    exact Classical.byContradiction fun h => a.2 (B.apart x y h i a.1 b.1)
  intro d hd
  obtain ⟨x,k⟩ := Bits.misses large d U sep
  have a : d.Agree (B.perm x • t).bits := by
    intro i l v w b e
    have u : J.has r i := Classical.byContradiction
      (fun h => k i l v b ⟨(B.perm x • t).covered e,h⟩)
    exact d.clear b (hd _ _ _ (atRoot (B.fixed x) i u l w e))
  obtain ⟨c,e,m⟩ := Bits.combine a
  exact ⟨c,e,x,m⟩

def Activated (B : Copies J K r t.dia) (F : I → κ → Bool) :=
  Bits.Meets F (Marked.restrict t (Marked.bare J κ r)).bits B.starts

theorem activate (large : DiagramForcing.Ample κ K)
    {F : I → κ → Bool} (generic : B.Activated F) (l : Marked.Live F t) :
    ∃ i, Marked.Live F (B.perm i • t) := by
  have m := Marked.restrict_face (bareBelow (J := J) (κ := κ) (p := t) B.root)
  obtain ⟨d,h,i,e⟩ := generic (l.under m.le) (B.dense large)
  exact ⟨i,fun j k v u => h _ _ _ (e j k v u)⟩

theorem different {i : I} (inside : J.has t.dia i) (outside : ¬ J.has r i) :
    Function.Injective (fun x => B.perm x • i) := by
  intro x y eq
  apply Classical.byContradiction
  intro h
  have hx := (J.moved (B.perm x) t.dia i).mpr inside
  have hy := (J.moved (B.perm y) t.dia i).mpr inside
  dsimp only at eq
  rw [← eq] at hy
  have inRoot := B.apart x y h _ hx hy
  have e := (B.fixed x).inv _ inRoot
  rw [cancelAct] at e
  exact outside (e.symm ▸ inRoot)

def subgroup (D' : Copies J (L × K) r t.dia) (l : L) : Copies J K r t.dia where
  perm x := D'.perm (l,x)
  root := D'.root
  fixed _ := D'.fixed _
  apart _ _ h := D'.apart _ _ (fun e => h (Prod.mk.inj e).2)

theorem many (D' : Copies J (L × K) r t.dia) (large : DiagramForcing.Ample κ K)
    {F : I → κ → Bool} (generic : ∀ l, (D'.subgroup l).Activated F) (l : Marked.Live F t)
    {i : I} (inside : J.has t.dia i) (outside : ¬ J.has r i)
    {u : D} (whole : ∀ a, D'.perm a • t.dia ≤ u)
    {X : Table J κ} (support : Supports r X) (h : (X i).holds t)
    {eligible : I → Prop} (ok : ∀ a, eligible (D'.perm a • i)) :
    ∃ f : L → I, Function.Injective f ∧
      ∀ x, eligible (f x) ∧ J.has u (f x) ∧ Sees F u (X (f x)) := by
  have active := fun x => (D'.subgroup x).activate large (generic x) l
  let m x := (x,Classical.choose (active x))
  refine ⟨fun x => D'.perm (m x) • i,?_,?_⟩
  · intro x y e
    exact (Prod.mk.inj (D'.different inside outside e)).1
  · intro x
    have a := whole (m x)
    have b := (J.moved (D'.perm (m x)) _ _).mpr inside
    have v := (sent (D'.perm (m x)) X t i).mpr h
    rw [support _ (D'.fixed _)] at v
    exact ⟨ok _,J.mono a b,Sees.up ⟨_,rfl,Classical.choose_spec (active x),v⟩ a⟩

end Copies
end Ground
end DiagramForcing

#print axioms DiagramForcing.Ground.Copies.dense
#print axioms DiagramForcing.Ground.Copies.many
