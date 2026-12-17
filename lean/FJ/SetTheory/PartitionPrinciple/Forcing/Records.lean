import FJ.SetTheory.PartitionPrinciple.Forcing.Resolve

/-!
Counting local classes by records. Only the chosen copies of one full
diagram are used here. A record consists of one embedding tag, a slot
of the full diagram and a small partial function on its slots.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {V A : Type 1}

namespace Bits

noncomputable def loc (f : V → I) (i : I) : Option V := by
  classical
  exact if u : ∃ v, f v = i then some (Classical.choose u) else none

theorem loc_eq {f : V → I} (k : Function.Injective f) (v : V) :
    loc f (f v) = some v := by
  unfold loc
  split
  · rename_i h
    rw [k (Classical.choose_spec h)]
  · exact False.elim (‹¬∃ u, f u = f v› ⟨v,rfl⟩)

theorem thinSlots {f : V → I} (k : Function.Injective f) (c : Bits I κ) :
    Thin (fun v => c.bit (f v)) := by
  obtain ⟨E,s,g,h⟩ := c.thin
  refine ⟨E,s,fun n => (g n).bind fun p => (loc f p.1).map fun v => (v,p.2),?_⟩
  intro v m b e
  obtain ⟨n,u⟩ := h _ _ _ e
  exact ⟨n,by simp only [u,Option.bind,loc_eq k,Option.map]⟩

def pull {f : V → I} (k : Function.Injective f) (c : Bits I κ) : Bits V κ :=
  ⟨fun v => c.bit (f v),c.clear,thinSlots k c⟩

end Bits

namespace Ground

/-- Slots for the two sorts together. The tag of r ≤ s is the unique
arrow along which s restricts to r. -/
structure Chart (J : Ground D I G) (full : D → Prop) (V A : Type 1) where
  slot : ∀ d, full d → V → I
  inj : ∀ d h, Function.Injective (slot d h)
  inside : ∀ d h v, J.has d (slot d h v)
  fills : ∀ d h i, J.has d i → ∃ v, slot d h v = i
  aligned : ∀ d e h k, ∃ g : G, ∀ v, g • slot d h v = slot e k v
  unique : ∀ d e h k (g : G), (∀ v, g • slot d h v = slot e k v) → g • d = e
  tag : ∀ (r d : D), r ≤ d → full d → A
  common : ∀ r d e dr er h k, tag r d dr h = tag r e er k →
    ∀ v, J.has r (slot d h v) → slot d h v = slot e k v

variable {full : D → Prop}

namespace Chart

variable (C : Chart J full V A) {s t : D}

theorem rootFixed {r : D} (rs : r ≤ s) (rt : r ≤ t) (a : full s) (b : full t)
    (e : C.tag r s rs a = C.tag r t rt b) {g : G}
    (h : ∀ v, g • C.slot s a v = C.slot t b v) : J.Fix r g := by
  intro i u
  obtain ⟨v,rfl⟩ := C.fills s a i (J.mono rs u)
  exact (h v).trans (C.common _ _ _ _ _ _ _ e v u).symm

theorem alignMarked {p u : Marked J κ} (a : full p.dia) (b : full u.dia)
    (e : p.bits.pull (C.inj _ a) = u.bits.pull (C.inj _ b)) {g : G}
    (h : ∀ v, g • C.slot p.dia a v = C.slot u.dia b v) : g • p = u := by
  have d := C.unique _ _ a b g h
  have r : (g • p).dia = u.dia := d
  apply Marked.ext r
  intro i k w
  by_cases l : J.has u.dia i
  · obtain ⟨v,rfl⟩ := C.fills _ b i l
    have eq : p.bit (C.slot p.dia a v) k w = u.bit (C.slot u.dia b v) k w :=
      congrArg (fun c => c.bit v k w) e
    refine Iff.trans ?_ (iff_of_eq eq)
    rw [← h v]
    exact Marked.actBit g p _ _ _
  · refine ⟨fun z => False.elim (l ?_),fun z => False.elim (l (u.covered z))⟩
    rw [← r]; exact (g • p).covered z

end Chart

namespace Rows

variable (R : Rows J κ q) (C : Chart J full V A) (F : I → κ → Bool) {r : Above q}

def record (_a : R.Rep F r) (t : Marked J κ) (l : full t.dia) (v : V)
    (e : r.val ≤ t.dia) : A × V × Bits V κ :=
  (C.tag r.val t.dia e l,v,t.bits.pull (C.inj _ l))

def SupportsRecord (a : R.Rep F r) (z : A × V × Bits V κ) :=
  ∃ t : Marked J κ, ∃ l : full t.dia, ∃ v, Marked.Live F t ∧
      ∃ h : R.Witness r.val a.val t (C.slot _ l v), z = R.record C F a t l v h.1

theorem records (wide : Wide J κ full) (generic : R.Resolves full F) (a : R.Rep F r) :
    ∃ z, R.SupportsRecord C F a z := by
  obtain ⟨t,i,l,k,h⟩ := R.realize wide generic a
  obtain ⟨v,rfl⟩ := C.fills _ l _ h.2.1
  exact ⟨_,t,l,v,k,h,rfl⟩

theorem determines {a b : R.Rep F r} {z : A × V × Bits V κ}
    (x : R.SupportsRecord C F a z) (y : R.SupportsRecord C F b z) :
    Quotient.mk (R.equivalent F r) a = Quotient.mk (R.equivalent F r) b := by
  obtain ⟨p,l,v,_,u,rfl⟩ := x
  obtain ⟨t,m,w,k,h,e⟩ := y
  have ⟨tag,rest⟩ := Prod.mk.inj e
  obtain ⟨rfl,bits⟩ := Prod.mk.inj rest
  obtain ⟨g,act⟩ := C.aligned _ _ l m
  have eq := C.alignMarked l m bits act
  have fix := C.rootFixed u.1 h.1 l m tag act
  have f := u.2.2.2.move g
  rw [eq,a.property.2.1 g fix,R.row_fixed g (fix.under r.over),act v] at f
  have ab : Same F t.dia a.val b.val := ⟨t,rfl,k,f.chain h.2.2.2.symm⟩
  exact Quotient.sound (ab.down h.1 a.property.2.1 b.property.2.1)

include C in
theorem bound (wide : Wide J κ full) (generic : R.Resolves full F) (r : Above q) :
    ∃ e : R.Classes F r → A × V × Bits V κ, Function.Injective e := by
  have haveRecord : ∀ x : R.Classes F r,
      ∃ z, ∃ a : R.Rep F r, Quotient.mk _ a = x ∧ R.SupportsRecord C F a z := by
    intro x
    induction x using Quotient.inductionOn with | _ a =>
      obtain ⟨z,h⟩ := R.records C F wide generic a
      exact ⟨z,a,rfl,h⟩
  refine ⟨fun x => Classical.choose (haveRecord x),?_⟩
  intro x y k
  obtain ⟨a,ax,h⟩ := Classical.choose_spec (haveRecord x)
  obtain ⟨b,by',l⟩ := Classical.choose_spec (haveRecord y)
  dsimp only at k
  rw [k] at h
  exact ax.symm.trans ((R.determines C F h l).trans by')

end Rows
end Ground
end DiagramForcing

#print axioms DiagramForcing.Ground.Rows.determines
#print axioms DiagramForcing.Ground.Rows.bound
