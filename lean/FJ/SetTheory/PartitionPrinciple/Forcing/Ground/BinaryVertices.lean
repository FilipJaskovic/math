import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryIdeals

/-! A dense ground decision for the entire vertex. The root has already
been decided. Directedness of a name is required only densely, because
in the interval of subplacements there is a fixed least further
contraction witnessing it. -/

namespace DiagramForcing.Bits
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open LocalClasses
open Ground (Above)
variable {I κ P T : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  {kind : I → Bool} {q : Tile P T I kind} {r : Above q}
  {c : Bits I κ} {U : Bits I κ → Above q → Prop}

structure VertexName (c : Bits I κ) (r : Above q) (U : Bits I κ → Above q → Prop) : Prop where
  root : U c r
  inside : ∀ {d s}, c.Extends d → U d s → s ≤ r
  sub : ∀ {d s t}, c.Extends d → U d s → s ≤ t → t ≤ r → U d t
  stronger : ∀ {d e s}, c.Extends d → d.Extends e → U d s → U e s
  pair : ∀ {d s t}, c.Extends d → U d s → U d t →
    d.Dense (fun e => ∃ w, U e w ∧ w ≤ s ∧ w ≤ t)
  regular : ∀ {d s}, c.Extends d → d.Dense (fun e => U e s) → U d s

namespace VertexName
variable (u : VertexName c r U)

include u in
theorem actualPair {d s t} (cd : c.Extends d) (a : U d s) (b : U d t) :
    ∃ w, U d w ∧ w ≤ s ∧ w ≤ t := by
  obtain ⟨x,f⟩ := (show s.val ≤ r.val from u.inside cd a)
  obtain ⟨y,g⟩ := (show t.val ≤ r.val from u.inside cd b)
  obtain ⟨z,h⟩ := r.over
  obtain ⟨v,k,_⟩ := System.joins ⟨z,(f.factors h).mpr s.over,(g.factors h).mpr t.over⟩
  obtain ⟨m,l,j,n⟩ := f.inter g k.left k.right
  let w : Above q := ⟨m,(l.factors h).mp
    (k.least ((f.factors h).mpr s.over) ((g.factors h).mpr t.over))⟩
  refine ⟨w,u.regular cd ?_,j,n⟩
  intro e de
  obtain ⟨p,ep,b',y',p₁,p₂⟩ := u.pair cd a b e de
  have cp := (cd.next de).next ep
  obtain ⟨a',f'⟩ := (show b'.val ≤ r.val from u.inside cp y')
  have w' : b' ≤ w := (l.factors f').mp
    (k.least ((f.factors f').mpr p₁) ((g.factors f').mpr p₂))
  exact ⟨p,ep,u.sub cp y' w' l.below⟩

def member (U : Bits I κ → Above q → Prop) (r : Above q) (d : Bits I κ) (f : P) :=
  ∃ s, U d s ∧ s.val.Along r.val f

include u in
theorem cross : Directed c (member U r) := by
  obtain ⟨a,x⟩ := (show r.val ≤ r.val from Order.rfl)
  refine ⟨⟨a,r,u.root,x⟩,?_,?_⟩
  · rintro d e _ cd de ⟨s,w,l⟩
    exact ⟨s,u.stronger cd de w,l⟩
  rintro d _ _ cd ⟨s,w,l⟩ ⟨t,v,k⟩
  obtain ⟨n,h,p,m⟩ := u.actualPair cd w v
  obtain ⟨b,y⟩ := (show n.val ≤ r.val from u.inside cd h)
  exact ⟨b,⟨n,h,y⟩,(l.factors y).mpr p,(k.factors y).mpr m⟩

include u in
theorem decide (M : Gauge T) : c.Dense (fixedOn U) := by
  intro d cd
  obtain ⟨e,de,b⟩ := u.cross.cofinal M d cd
  have ce := cd.next de
  refine ⟨e,de,?_⟩
  intro z ez s
  refine ⟨?_,u.stronger ce ez⟩
  intro k
  have a := u.inside (ce.next ez) k
  obtain ⟨f,l⟩ := (show s.val ≤ r.val from a)
  obtain ⟨g,⟨t,m,h⟩,p⟩ := b z ez f ⟨s,k,l⟩
  exact u.sub ce m ((l.factors h).mp p) a

include u in
theorem find (M : Gauge T) :
    c.Dense (fun d => ∃ v : Vertex (Above q), v.root = r ∧
      ∀ e, d.Extends e → ∀ s, U e s ↔ v.has s) := by
  intro d cd
  obtain ⟨e,de,h⟩ := u.decide M d cd
  have ce := cd.next de
  exact ⟨e,de,⟨r,U e,u.stronger (Extends.self _) ce u.root,u.inside ce,
    u.sub ce,u.actualPair ce⟩,rfl,h⟩

end VertexName
end DiagramForcing.Bits

namespace DiagramStage.Construction.Ordinals
open DiagramForcing LocalClasses
open Ground (Above)

theorem oldVertex {q : S.conditions} {r : Above q} {c : Bits (Setup.labels Labels) RowLength}
    {U : Bits (Setup.labels Labels) RowLength → Above q → Prop}
    (h : Bits.VertexName c r U) :
    c.Dense (fun d => ∃ v : Vertex (Above q), v.root = r ∧
      ∀ e, d.Extends e → ∀ s, U e s ↔ v.has s) :=
  h.find S.D.gauge

end DiagramStage.Construction.Ordinals
#print axioms DiagramStage.Construction.Ordinals.oldVertex
