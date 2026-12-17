import FJ.SetTheory.PartitionPrinciple.Forcing.Names.SingleLabels

/-! A vertical restriction on the ground poset. Once established for
ground placements, all its properties below are finite tests on given
placements. Only the predicates under test can vary in the extension. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]

structure Window (J : Ground D I G) (q : D) (H : Type 1) [Group H]
    [Action H (Above q)] where
  part : Above q → Above q
  below : ∀ r, part r ≤ r
  route : ∀ {r t : Above q}, r ≤ t → part r ≤ part t ∧
    J.Separated (part r).val r.val (part t).val
  moved : ∀ (a : H) r, part (a • r) = a • part r

namespace Window
variable (w : Window J q H)

def flat (v : Vertex (Above q)) := v.has (w.part v.root)
def outside (L : Fixing J q H) : Single J q H Ω where
  atD _ r i := J.has r.val i ∧ ¬ J.has (w.part r).val i
  has := And.left
  agree := by
    intro _ r t i k h
    obtain ⟨e,n⟩ := w.route k
    exact ⟨fun u => ⟨J.mono k h,fun v => u.2 (n _ h v)⟩,fun u => ⟨h,fun v => u.2 (J.mono e v)⟩⟩
  push := by intro a u r i; rw [w.moved,L.index,L.acts,L.acts,J.moved,J.moved]

def low (X : Table J κ) (F : I → κ → Bool) :=
  ∀ (m : Marked J κ) i (e : q ≤ m.dia), m.Live F → J.has m.dia i → (X i).holds m →
    J.has (w.part ⟨m.dia,e⟩).val i

variable {R : Rows J κ q}

theorem supported {r : Above q} {i : I} (h : J.has r.val i) : Supports r.val (R.row i) := by
  intro g u
  have l : J.Fix r.val g := u
  have z := R.row_fixed g (l.under r.over) i
  rw [l _ h] at z
  exact z

omit [Action H I] [OrderedAction H (Above q)] in
theorem available (wide : Wide J κ full) (generic : R.Resolves full F)
    (h : w.low R.domain F) (cap : J.Intersections q) (r : Above q) (a : R.Classes F r) :
    (R.family F cap).occurs (r := r) a (w.part r) := by
  induction a using Quotient.inductionOn with | _ b =>
    obtain ⟨m,i,_,l,e⟩ := R.realize wide generic b
    let t : Above q := ⟨m.dia,trans r.over e.1⟩
    have u := h m i t.over l e.2.1 e.2.2.1
    have same : Same F t.val b.val (R.row i) := ⟨m,rfl,l,e.2.2.2⟩
    have z := R.localBelow F (r := w.part t) (s := t) (w.below _)
      (R.promote F b (r:=r) (s:=t) e.1) (R.admitted i) (supported (r:=w.part t) u) same
    let y : R.Classes F (w.part t) := Quotient.mk _ ⟨R.row i,z⟩
    have eq : R.includeAt F (r:=r) (s:=t) e.1 (Quotient.mk _ b) =
        R.includeAt F (r:=w.part t) (s:=t) (w.below t) y := Quotient.sound same
    obtain ⟨d,k⟩ := w.route (r:=r) (t:=t) e.1
    obtain ⟨c,f,_⟩ := R.restrict_equal F (r:=r) (s:=w.part t) (d:=w.part r) (u:=t)
      e.1 (w.below _) (Quotient.mk _ b) y eq (w.below _) d k
    exact ⟨w.below _,c,f⟩

omit [Action H I] [OrderedAction H (Above q)] in
theorem case_low (wide : Wide J κ full) (generic : R.Resolves full F)
    (h : w.low R.domain F) (cap : J.Intersections q) (v : Vertex (Above q))
    (x : (R.family F cap).Exact v) : w.flat v :=
  Eq.mp (congrArg (fun z => z.has (w.part v.root)) x.property)
    (w.available wide generic h cap v.root x.val)


theorem case_high (L : Fixing J q H) (N : Positions J q H M) (u : Ω)
    (v : Vertex (Above q)) (x : (((w.outside L).labels N).display.localAt u).Exact v) :
    ¬ w.flat v :=
  fun h => x.val.property.2 ((((w.outside L).profile N u v x.val).mp x.property
    _ (w.below _)).mp h)

omit [OrderedAction H (Above q)] in
theorem pool (L : Fixing J q H) {v : Vertex (Above q)} (e : ¬ w.flat v)
    (u : Ω) (h : ∃ f : M → I, Function.Injective f ∧ ∀ i, HasProfile J v (f i)) :
    (w.outside L).Pool M u v := by
  obtain ⟨f,z,a⟩ := h
  refine ⟨f,z,fun i => ⟨⟨(a i _ Order.rfl).mp v.top,?_⟩,a i⟩⟩
  exact fun k => e ((a i _ (w.below _)).mpr k)

end Window

structure Parents (w : Window J q H) [Action H I] where
  parent : I → Prop
  retained : ∀ r i, J.has r.val i → parent i → J.has (w.part r).val i
  moves : ∀ (a : H) i, parent (a • i) ↔ parent i

namespace Parents
variable {w : Window J q H} (P : Parents w) (L : Fixing J q H)

def singles : Single J q H Ω where
  atD _ r i := J.has r.val i ∧ P.parent i
  has := And.left
  agree e h := ⟨fun a => ⟨J.mono e h,a.2⟩,fun a => ⟨h,a.2⟩⟩
  push := by intro a u r i; rw [L.index,L.acts,J.moved,←L.index,P.moves]

theorem all_flat (N : Positions J q H M) (u : Ω) (v : Vertex (Above q))
    (x : (((P.singles L).labels N).display.localAt u).Exact v) : w.flat v := by
  have h := ((P.singles L).profile N u v x.val).mp x.property
  exact (h _ (w.below _)).mpr (P.retained _ _ x.val.property.1 x.val.property.2)

omit [OrderedAction H (Above q)] in
theorem pool (v : Vertex (Above q)) (u : Ω)
    (h : ∃ f : M → I, Function.Injective f ∧ ∀ i, HasProfile J v (f i) ∧ P.parent (f i)) :
    (P.singles L).Pool M u v := by
  obtain ⟨f,z,a⟩ := h
  exact ⟨f,z,fun i => ⟨⟨((a i).1 _ Order.rfl).mp v.top,(a i).2⟩,(a i).1⟩⟩

omit [OrderedAction H (Above q)] in
theorem actual (u : Ω) {d : Cone (Above q)} (cover : ∀ i, ∃ r, d.seen r ∧ J.has r.val i) :
    (P.singles L).carrier u d = P.parent := by
  funext i
  apply propext
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h
  intro h
  obtain ⟨r,z,a⟩ := cover i
  exact ⟨r,z,a,h⟩

end Parents
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Window.case_low
#print axioms DiagramForcing.Ground.Window.case_high
