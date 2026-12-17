import FJ.SetTheory.PartitionPrinciple.Forcing.Batches

/-! Embeddings of a finite prescription retain precisely the old indices.
The extension from the occupied slots to a whole fresh placement is used
only after the forced part is checked to be a sorted partial bijection. -/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open DiagramStage (Attachment Joint)
open Point

/-- The final monoid and position category realize a prescription.
The three intersection fields are the conclusions of the merger step,
required at the end of the construction. -/
structure Frame {L : Type 1} (A : Attachment L P T) where
  embed : L → P
  domain : ∀ i, source (embed i) = A.start i
  joint : ∀ {i j} (w : Joint A.parent A.start A.rel i j), embed i * w.l = embed j * w.r
  meet : ∀ {i j} (w : Joint A.parent A.start A.rel i j),
    Join (embed i) (embed j) (embed i*w.l) ∧
      Join (endpt (embed i)) (endpt (embed j)) (endpt (embed i*w.l))
  disjoint : ∀ {i j}, (∀ x y, A.parent.atPoint i x ≠ A.parent.atPoint j y) →
    ¬ LiftedProbe.Compatible (endpt (embed i)) (endpt (embed j))

namespace Batch
variable {L : Type 1} {kind : I → Bool} {B : Batch P T L kind} (E : Frame B.prescription)
  {i j : L} {x y : T ⊕ P}

theorem permitted (u : openAt (B.tile i).level x) : openAt (source (E.embed i)) x := by
  rw [E.domain]
  exact u

theorem connectionFits (w : B.connection i j) :
    fits (E.embed i) w.l ∧ fits (E.embed j) w.r := by
  rw [System.fitsIff,System.fitsIff,E.domain,E.domain]
  exact ⟨w.li,w.rj⟩

theorem correlated (w : B.connection i j)
    (u : openAt (B.tile i).level x) (v : openAt (B.tile j).level y) :
    (B.tile i).index x u = (B.tile j).index y v ↔
      ∃ z, openAt (source w.l) z ∧ x = shift w.l z ∧ y = shift w.r z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      refine (B.parents.equal.symm.trans (w.parents a b)).trans ?_
      constructor
      · rintro ⟨t,c,d⟩
        exact ⟨.inl t,True.intro,congrArg Sum.inl c,congrArg Sum.inl d⟩
      · rintro ⟨z,_,c,d⟩
        cases z with
        | inl t => exact ⟨t,Sum.inl.inj c,Sum.inl.inj d⟩
        | inr => contradiction
    | inr b =>
      constructor
      · intro e
        have l := (B.tile i).typed ((B.tile i).placed u)
        rw [e,(B.tile j).typed ((B.tile j).placed v)] at l
        contradiction
      · rintro ⟨z,_,c,d⟩; cases z <;> contradiction
  | inr a =>
    cases y with
    | inl b =>
      constructor
      · intro e
        have l := (B.tile i).typed ((B.tile i).placed u)
        rw [e,(B.tile j).typed ((B.tile j).placed v)] at l
        contradiction
      · rintro ⟨z,_,c,d⟩; cases z <;> contradiction
    | inr b =>
      refine (w.leaves (p := a) (q := b) u v).trans ?_
      constructor
      · rintro ⟨t,h,c,d⟩
        exact ⟨.inr t,System.fitsIff.mp h,congrArg Sum.inr c,congrArg Sum.inr d⟩
      · rintro ⟨z,h,c,d⟩
        cases z with
        | inl => contradiction
        | inr t => exact ⟨t,System.fitsIff.mpr h,Sum.inr.inj c,Sum.inr.inj d⟩

theorem bothSides (w : B.connection i j) (u : openAt (source w.l) x) :
    shift (E.embed i) (shift w.l x) = shift (E.embed j) (shift w.r x) := by
  obtain ⟨p,q⟩ := connectionFits E w
  rw [consecutive p u,consecutive q (show openAt (source w.r) x from w.domain ▸ u),E.joint w]

theorem matching (u : openAt (B.tile i).level x) (v : openAt (B.tile j).level y)
    (e : (B.tile i).index x u = (B.tile j).index y v) :
    shift (E.embed i) x = shift (E.embed j) y := by
  obtain ⟨w⟩ := B.connects ⟨_,(B.tile i).idx_mem u,e.symm ▸ (B.tile j).idx_mem v⟩
  obtain ⟨z,k,rfl,rfl⟩ := (correlated w u v).mp e
  exact bothSides E w k

theorem collision (u : openAt (B.tile i).level x) (v : openAt (B.tile j).level y)
    (e : shift (E.embed i) x = shift (E.embed j) y) :
    Nonempty (B.connection i j) := by
  have z : LiftedProbe.Compatible (endpt (E.embed i)) (endpt (E.embed j)) := by
    have p := Point.range (permitted E u)
    have q := Point.range (permitted E v)
    rw [e] at p
    generalize shift (E.embed j) y = a at p q
    cases a with
    | inl h => exact ⟨h,p,q⟩
    | inr h => exact ⟨endpt h,System.hor p,System.hor q⟩
  apply Classical.byContradiction
  intro n
  apply E.disjoint _ z
  intro a b k
  apply n
  have h : (B.tile i).parent a = (B.tile j).parent b := B.parents.equal.mp k
  unfold Tile.parent at h
  exact B.connects ⟨_,(B.tile i).idx_mem (x := .inl a) True.intro,
    h.symm ▸ (B.tile j).idx_mem (x := .inl b) True.intro⟩

theorem preciseJoin (u : openAt (B.tile i).level x) (v : openAt (B.tile j).level y)
    (e : shift (E.embed i) x = shift (E.embed j) y) :
    (B.tile i).index x u = (B.tile j).index y v := by
  obtain ⟨w⟩ := collision E u v e
  have p := Point.range (permitted E u)
  have q := Point.range (permitted E v)
  rw [← e] at q
  obtain ⟨l,m⟩ := E.meet w
  obtain ⟨z,h,t⟩ := Point.obtains (Point.least l m p q)
  obtain ⟨a,b⟩ := connectionFits E w
  rw [System.prodSource a] at h
  rw [← consecutive a h] at t
  have k : openAt (source w.r) z := w.domain ▸ h
  exact (correlated w u v).mpr ⟨z,h,shiftInj (permitted E u) (shiftOpen
    (System.fitsIff.mp a) h) t.symm,shiftInj (permitted E v)
    (shiftOpen (System.fitsIff.mp b) k) (e.symm.trans (t.symm.trans (bothSides E w h)))⟩

def occupied (z : T ⊕ P) (k : I) :=
  ∃ i x, (B.tile i).puts x k ∧ shift (E.embed i) x = z

theorem typed {z k} (h : occupied E z k) : kind k = color z := by
  obtain ⟨i,x,p,rfl⟩ := h
  exact ((B.tile i).typed p).trans (shiftColor _ _).symm

theorem single {z k l} (h : occupied E z k) (e : occupied E z l) : k = l := by
  obtain ⟨i,x,u,rfl⟩ := h
  obtain ⟨j,y,v,a⟩ := e
  have m := preciseJoin E (Tile.allowed v) (Tile.allowed u) a
  exact (Tile.idx_eq u _).symm.trans (m.symm.trans (Tile.idx_eq v _))

theorem faithful {z z' k} (h : occupied E z k) (e : occupied E z' k) : z = z' := by
  obtain ⟨i,x,u,rfl⟩ := h
  obtain ⟨j,y,v,rfl⟩ := e
  exact matching E (Tile.allowed u) (Tile.allowed v)
    ((Tile.idx_eq u _).trans (Tile.idx_eq v _).symm)

end Batch

/-- Size hypothesis on the indices. Every partial assignment of distinct
indices of the correct sort to the full diagram extends to a placement. -/
def Fillable (P T : Type 1) [Monoid T] [Order P] [Mul P] [System P T] (kind : I → Bool) :=
  ∀ a : T ⊕ P → I → Prop, (∀ {x i}, a x i → kind i = color x) →
    (∀ {x i j}, a x i → a x j → i = j) → (∀ {x y i}, a x i → a y i → x = y) →
    ∃ t : Tile P T I kind, t.level = 1 ∧ ∀ {x i}, a x i → t.puts x i

variable {L : Type 1} {kind : I → Bool}

theorem Batch.amalgamate {B : Batch P T L kind} (E : Frame B.prescription)
    (room : Fillable P T kind) : ∃ t : Tile P T I kind, t.level = 1 ∧ ∀ i, B.tile i ≤ t := by
  obtain ⟨t,h,a⟩ := room (occupied E) (typed E) (single E) (faithful E)
  refine ⟨t,h,fun i => ⟨E.embed i,?_,E.domain i,?_⟩⟩
  · rw [h]
    exact HorizontalProbe.initial _
  · exact fun e => a ⟨i,_,e,rfl⟩

end
end DiagramForcing

#print axioms DiagramForcing.Batch.amalgamate
#print axioms DiagramForcing.Batch.preciseJoin
