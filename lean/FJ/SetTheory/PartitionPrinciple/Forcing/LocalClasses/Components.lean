import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
Coherence of exact fibres, with no group or forcing assumptions.
Order on placements in this file is inclusion of subdiagrams,
so a smaller element is a contraction. The local carriers can be
entirely different over incompatible placements.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)

variable {D : Type 1} [Order D]

structure Vertex (D : Type 1) [Order D] where
  root : D
  has : D → Prop
  top : has root
  inside : ∀ {s}, has s → s ≤ root
  up : ∀ {s t}, has s → s ≤ t → t ≤ root → has t
  pair : ∀ {s t}, has s → has t → ∃ u, has u ∧ u ≤ s ∧ u ≤ t

namespace Vertex

variable {r s t u v : Vertex D}

structure On (s r : Vertex D) : Prop where
  below : s.root ≤ r.root
  exact : ∀ x, s.has x ↔ r.has x ∧ x ≤ s.root

theorem On.covers (h : s.On r) : r.has s.root := ((h.exact _).mp s.top).1

theorem On.refl (r : Vertex D) : r.On r :=
  ⟨Order.rfl,fun _ => ⟨fun h => ⟨h,r.inside h⟩,And.left⟩⟩

theorem On.follow (st : s.On t) (tu : t.On u) : s.On u := by
  refine ⟨trans st.below tu.below,?_⟩
  intro x
  rw [st.exact,tu.exact]
  exact ⟨fun ⟨⟨p,_⟩,q⟩ => ⟨p,q⟩,fun ⟨p,q⟩ => ⟨⟨p,trans q st.below⟩,q⟩⟩

theorem On.comparable (su : s.On u) (tu : t.On u) (e : s.root ≤ t.root) :
    s.On t := by
  refine ⟨e,?_⟩
  intro x
  rw [su.exact,tu.exact]
  exact ⟨fun ⟨p,q⟩ => ⟨⟨p,trans q e⟩,q⟩,fun ⟨⟨p,_⟩,q⟩ => ⟨p,q⟩⟩

def restrict (r : Vertex D) {d : D} (h : r.has d) : Vertex D where
  root := d
  has x := r.has x ∧ x ≤ d
  top := ⟨h,Order.rfl⟩
  inside v := v.2
  up hx xy yd := ⟨r.up hx.1 xy (trans yd (r.inside h)),yd⟩
  pair hx hy := by
    obtain ⟨u,hu,ux,uy⟩ := r.pair hx.1 hy.1
    exact ⟨u,⟨hu,trans ux hx.2⟩,ux,uy⟩

theorem contract (r : Vertex D) {d : D} (h : r.has d) : (r.restrict h).On r :=
  ⟨r.inside h,fun _ => Iff.rfl⟩

def Link (r s : Vertex D) := ∃ t : Vertex D, t.On r ∧ t.On s

theorem On.link (sr : s.On r) : s.Link r := ⟨s,On.refl _,sr⟩

theorem On.diamond (sr : s.On r) (tr : t.On r) : s.Link t := by
  obtain ⟨d,h,ds,dt⟩ := r.pair sr.covers tr.covers
  exact ⟨r.restrict h,(r.contract h).comparable sr ds,(r.contract h).comparable tr dt⟩

theorem Link.refl (r : Vertex D) : r.Link r := (On.refl r).link

theorem Link.symm (h : r.Link s) : s.Link r := let ⟨t,u,v⟩ := h; ⟨t,v,u⟩

theorem Link.transitive (h : r.Link s) (k : s.Link t) : r.Link t := by
  obtain ⟨a,ar,as'⟩ := h
  obtain ⟨b,bs,bt⟩ := k
  obtain ⟨c,ca,cb⟩ := as'.diamond bs
  exact ⟨c,ca.follow ar,cb.follow bt⟩

theorem cofinal (seq : Nat → Vertex D) (localPath : ∀ i, (seq i).On r)
    (path : ∀ x, r.has x → ∃ i, (seq i).root ≤ x) (h : r.Link s) :
    ∃ i, (seq i).On s := by
  obtain ⟨t,tr,ts⟩ := h
  obtain ⟨i,e⟩ := path _ tr.covers
  exact ⟨i,((localPath i).comparable tr e).follow ts⟩

end Vertex

/-- An injective family of local carriers with descent to a subdiagram
of any two subdiagrams supporting the same element. -/
structure Family (D : Type 1) [Order D] where
  atD : D → Type 1
  inc : ∀ {s r}, s ≤ r → atD s → atD r
  unit : ∀ {s} (x : atD s), inc Order.rfl x = x
  compose : ∀ {s r t} (sr : s ≤ r) (rt : r ≤ t) (x : atD s),
    inc rt (inc sr x) = inc (trans sr rt) x
  mono : ∀ {s r} (sr : s ≤ r), Function.Injective (inc sr)
  descend : ∀ {s r t} (sr : s ≤ r) (tr : t ≤ r) (x : atD s) (y : atD t),
    inc sr x = inc tr y →
      ∃ (u : D) (us : u ≤ s) (_ : u ≤ t) (z : atD u), inc us z = x

namespace Family

variable (A : Family D) {s r t d : D}

def occurs (x : A.atD r) (s : D) := ∃ (sr : s ≤ r) (y : A.atD s), A.inc sr y = x

def support (x : A.atD r) : Vertex D where
  root := r
  has := A.occurs x
  top := ⟨Order.rfl,x,A.unit _⟩
  inside hx := let ⟨p,_⟩ := hx; p
  up := by
    rintro s t ⟨sr,y,e⟩ st tr
    exact ⟨tr,A.inc st y,(A.compose st tr y).trans e⟩
  pair := by
    rintro s t ⟨sr,y,e⟩ ⟨tr,z,k⟩
    obtain ⟨u,us,ut,w,h⟩ := A.descend sr tr y z (e.trans k.symm)
    refine ⟨u,⟨trans us sr,w,?_⟩,us,ut⟩
    rw [← A.compose us sr,h,e]

theorem inclusion (sr : s ≤ r) (x : A.atD s) :
    (A.support x).On (A.support (A.inc sr x)) := by
  refine ⟨sr,?_⟩
  intro u
  constructor
  · rintro ⟨us,y,e⟩
    refine ⟨⟨trans us sr,y,?_⟩,us⟩
    rw [← A.compose us sr,e]
  · rintro ⟨⟨ur,y,e⟩,us⟩
    exact ⟨us,y,A.mono sr ((A.compose us sr y).trans e)⟩

theorem uniqueAbove {v w u : Vertex D} (uv : u.On v) (uw : u.On w)
    (r : v.root = w.root) : v = w := by
  have agree : ∀ s, v.has s ↔ w.has s := by
    intro s
    constructor
    · intro vs
      obtain ⟨z,h,zu,zs⟩ := v.pair uv.covers vs
      have uz := (uv.exact _).mpr ⟨h,zu⟩
      exact w.up ((uw.exact _).mp uz).1 zs (r ▸ v.inside vs)
    · intro ws
      obtain ⟨z,h,zu,zs⟩ := w.pair uw.covers ws
      have uz := (uw.exact _).mpr ⟨h,zu⟩
      exact v.up ((uv.exact _).mp uz).1 zs (r.symm ▸ w.inside ws)
  have e := funext fun s => propext (agree s)
  cases v
  cases w
  simp_all only


abbrev Exact (v : Vertex D) := {x : A.atD v.root // A.support x = v}

variable {u v : Vertex D}

def lift (uv : u.On v) (x : A.Exact u) : A.Exact v := by
  refine ⟨A.inc uv.below x.val,?_⟩
  have h := A.inclusion uv.below x.val
  rw [x.property] at h
  exact uniqueAbove h uv rfl

theorem inj (uv : u.On v) : Function.Injective (A.lift uv) := by
  intro x y h
  exact Subtype.ext (A.mono _ (congrArg Subtype.val h))

theorem onto (uv : u.On v) (y : A.Exact v) : ∃ x, A.lift uv x = y := by
  have h := uv.covers
  have occ : (A.support y.val).has u.root := by rw [y.property]; exact h
  obtain ⟨e,x,eq⟩ := occ
  have k := A.inclusion e x
  rw [eq,y.property] at k
  have a := Vertex.On.comparable k uv Order.rfl
  exact ⟨⟨x,uniqueAbove (Vertex.On.refl _) a rfl⟩,Subtype.ext eq⟩

end Family
end LocalClasses
#print axioms LocalClasses.Vertex.cofinal
#print axioms LocalClasses.Family.onto
