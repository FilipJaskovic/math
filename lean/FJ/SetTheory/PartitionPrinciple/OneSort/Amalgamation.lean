import FJ.SetTheory.PartitionPrinciple.OneSort.Completion
import FJ.SetTheory.PartitionPrinciple.Forcing.TileWindows

/-! Amalgamation at a common full tile. An overlap joint is forced by
the two coordinate maps of that tile. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
open DiagramForcing
variable {P T I L : Type 1} [Monoid T] [Order P] [Mul P] [System P T] {kind : I → Bool}
variable {s t r : Tile P T I kind}


def Touch (s t : Tile P T I kind) :=
  ∃ r, r.Full ∧ r ≤ s ∧ r ≤ t ∧ (Tile.sites P T kind).Separated r s t

theorem Touch.flip (h : Touch s t) : Touch t s := by
  obtain ⟨r,a,b,c,d⟩ := h
  exact ⟨r,a,c,b,d.symm⟩

theorem Touch.same (s : Tile P T I kind) (h : s.Full) : Touch s s :=
  ⟨s,h,Order.rfl,Order.rfl,fun _ e _ => e⟩

theorem Touch.pairable (h : Touch s t) : s.Pairable t := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact .ofMeet a b c

theorem jointFull (B : Batch P T L kind) (h : ∀ i j, Touch (B.tile i) (B.tile j))
    {i j} (c : B.connection i j) : root c.l = endpt c.l := by
  obtain ⟨v,u,⟨f,a⟩,⟨g,b⟩,k⟩ := h i j
  let d : B.connection i j :=
    ⟨f,g,a.into,b.into,a.fromLevel.trans b.fromLevel.symm,
      fun x y => B.parents.equal.trans (Tile.sharedParents a b k x y),
      fun x y => Tile.sharedChildren a b k x y⟩
  have e := Order.antisymm (Pattern.earlier (A:=B.prescription) c d).1
    (Pattern.earlier (A:=B.prescription) d c).1
  exact (congrArg root e).trans ((Tile.fromFull u a).trans (congrArg endpt e.symm))

theorem amalgamate (room : Fillable P T kind) (m : PlainBuilds P T L) (B : Batch P T L kind)
    (e : ∀ i, (B.tile i).Full) (h : ∀ i j, Touch (B.tile i) (B.tile j)) :
    ∃ t, t.Full ∧ ∀ i, B.tile i ≤ t := by
  obtain ⟨v⟩ := m B.prescription e (jointFull B h)
  exact Batch.amalgamate v room

theorem binary (room : Fillable P T kind) (m : PlainBuilds P T Two)
    (a : s.Full) (b : t.Full) (e : Touch s t) : ∃ w, s ≤ w ∧ t ≤ w := by
  let B := Tile.pair s t e.pairable
  have z : ∀ i, (B.tile i).Full := by rintro (_|_); exact a; exact b
  have h : ∀ i j, Touch (B.tile i) (B.tile j) := by
    rintro (_|_) (_|_)
    · exact .same _ a
    · exact e
    · exact e.flip
    exact .same _ b
  obtain ⟨w,_,k⟩ := amalgamate room m B z h
  exact ⟨w,k .lo,k .hi⟩

theorem ternary (room : Fillable P T kind) (m : PlainBuilds P T (Option Two))
    (a : r.Full) (b : s.Full) (c : t.Full)
    (x : Touch s r) (y : Touch t r) (z : Touch s t) :
    ∃ w, r ≤ w ∧ s ≤ w ∧ t ≤ w := by
  let B := Tile.triple r s t x.pairable y.pairable z.pairable
  have u : ∀ i, (B.tile i).Full := by rintro (_|(_|_)); exact a; exact b; exact c
  have h : ∀ i j, Touch (B.tile i) (B.tile j) := by
    rintro (_|(_|_)) (_|(_|_))
    · exact .same _ a
    · exact x.flip
    · exact y.flip
    · exact x
    · exact .same _ b
    · exact z
    · exact y
    · exact z.flip
    exact .same _ c
  obtain ⟨w,_,k⟩ := amalgamate room m B u h
  exact ⟨w,k none,k (some .lo),k (some .hi)⟩

end Construction.Plain
end
end DiagramStage
