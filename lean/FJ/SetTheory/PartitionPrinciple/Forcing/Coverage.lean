import FJ.SetTheory.PartitionPrinciple.Forcing.TileGround
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Capacity
import FJ.SetTheory.PartitionPrinciple.Forcing.Activation

/-! Covering a binary condition by a full diagram. Omitted positions in each sort can accommodate every small support. -/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open Point
variable {kind : I → Bool} {f g : P} {N : Type _} {κ : Type 1}

structure Holes (f : P) (N : Type _) where
  free : Bool → N → T ⊕ P
  typed : ∀ b n, color (free b n) = b
  injects : ∀ {b c n m}, free b n = free c m → n = m
  absent : ∀ b n, ¬ beyond f (free b n)

namespace Holes

theorem before {x : T ⊕ P} (h : f ≤ g) (e : beyond g x) : beyond f x := by
  cases x with
  | inl => exact trans (System.hor h) e
  | inr => exact trans h e

def keep (H : Holes f N) (h : f ≤ g) : Holes g N where
  free := H.free
  typed := H.typed
  injects := H.injects
  absent b n e := H.absent b n (before h e)

def ofParents (b : endpt f ≠ 1) (x : N → T) (k : Function.Injective x)
    (o : ∀ n, ¬ endpt f ≤ x n) : Holes f N where
  free
    | true, n => .inl (x n)
    | false, n => .inr (Classical.choose (System.idAt (P := P) (x n)))
  typed := by intro c n; cases c <;> rfl
  injects := by
    intro a d n m e
    cases a <;> cases d <;> simp only [reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq] at e
    · have h := congrArg root e
      rw [(Classical.choose_spec (System.idAt (P := P) (x n))).2,
          (Classical.choose_spec (System.idAt (P := P) (x m))).2] at h
      exact k h
    · exact k e
  absent := by
    intro c n
    cases c with
    | true => exact o n
    | false =>
      intro e
      have h := System.hor (p := f) (q := Classical.choose (System.idAt (P := P) (x n))) e
      rw [(Classical.choose_spec (System.idAt (P := P) (x n))).1] at h
      exact b (Order.antisymm h (HorizontalProbe.initial _))

end Holes

/-- An enumeration may contain other indices as well. -/
def Enumerates (U : I → Prop) (N : Type _) :=
  ∃ f : N → Option I, ∀ i, U i → ∃ n, f n = some i

open DiagramStage.Construction (Capacity Size FitsRows)
theorem bitsPlus {M : Type 1} [Capacity M] [FitsRows M κ] (c : Bits I κ) (i : Option I) :
    Enumerates (fun j => i = some j ∨ ∃ k v, c.bit j k v) M := by
  classical
  obtain ⟨J,s,f,h⟩ := c.thin
  let a (n : Option J) := n.elim i fun t => (f t).map Prod.fst
  obtain ⟨u,l⟩ := s.option.fits (M:=M)
  let e (m : M) := if y : ∃ x, u x = m then a (Classical.choose y) else none
  have get (x) : e (u x) = a x := by
    have y : ∃ t, u t = u x := ⟨x,rfl⟩
    simp only [e,dif_pos y,l (Classical.choose_spec y)]
  refine ⟨e,?_⟩
  rintro j (k | ⟨z,v,w⟩)
  · exact ⟨u none,(get none).trans k⟩
  obtain ⟨n,t⟩ := h _ _ _ w
  exact ⟨u (some n),(get _).trans (by simp [a,t])⟩

namespace Tile

variable {s : Tile P T I kind}

theorem assign (room : Fillable P T kind) (a : source f = s.level) (H : Holes f N)
    {U : I → Prop} (h : Enumerates U N) :
    ∃ t, s.Along t f ∧ Full t ∧ ∀ i, U i → t.contains i := by
  obtain ⟨e,m⟩ := h
  let n i u := Classical.choose (m i u)
  have faithful : ∀ i j (u : U i) (v : U j), n i u = n j v → i = j := by
    intro i j u v k
    exact Option.some.inj ((Classical.choose_spec (m _ u)).symm.trans
      ((congrArg e k).trans (Classical.choose_spec (m _ v))))
  let labels (x : T ⊕ P) (i : I) :=
    (∃ z, s.puts z i ∧ shift f z = x) ∨
    (∃ u : U i, ¬ s.contains i ∧ H.free (kind i) (n i u) = x)
  have pos : ∀ {z i}, s.puts z i → openAt (source f) z :=
    fun k => a.symm ▸ allowed k
  have types : ∀ {x i}, labels x i → kind i = color x := by
    rintro _ _ (⟨z,l,rfl⟩|⟨u,_,rfl⟩)
    · exact (s.typed l).trans (shiftColor _ _).symm
    · exact (H.typed _ _).symm
  have single : ∀ {x i j}, labels x i → labels x j → i = j := by
    rintro _ i j (⟨z,l,rfl⟩|⟨u,b,rfl⟩) (⟨w,c,k⟩|⟨v,d,k⟩)
    · have p := shiftInj (pos c) (pos l) k
      exact s.single l (p ▸ c)
    · exact False.elim (H.absent _ _ (k.symm ▸ Point.range (pos l)))
    · exact False.elim (H.absent _ _ (k ▸ Point.range (pos c)))
    · exact faithful j i v u (H.injects k) |>.symm
  have uniq : ∀ {x y i}, labels x i → labels y i → x = y := by
    rintro _ _ i (⟨z,l,rfl⟩|⟨u,b,rfl⟩) (⟨w,c,rfl⟩|⟨v,d,rfl⟩)
    · exact congrArg (shift f) (s.faithful l c)
    · exact False.elim (d ⟨_,l⟩)
    · exact False.elim (b ⟨_,c⟩)
    · rfl
  obtain ⟨t,r,b⟩ := room labels types single uniq
  have k : s.Along t f :=
    ⟨by rw [r]; exact HorizontalProbe.initial _,a,fun h => b (.inl ⟨_,h,rfl⟩)⟩
  refine ⟨t,k,r,?_⟩
  intro i u
  by_cases w : s.contains i
  · exact k.mono w
  · exact ⟨_,b (.inr ⟨u,w,rfl⟩)⟩


theorem cover (room : Fillable P T kind) (e : source f = 1) (H : Holes f N)
    {U : I → Prop} (h : Enumerates U N) (s : Tile P T I kind) :
    ∃ t, s ≤ t ∧ Full t ∧ ∀ i, U i → t.contains i := by
  obtain ⟨w,k,l⟩ := System.idAt (P := P) s.level
  have p : fits f w := by
    rw [System.fitsIff]
    unfold System.into
    rw [e]
    exact HorizontalProbe.initial _
  obtain ⟨t,a,b,c⟩ := assign (s := s) room
    ((System.prodSource p).trans (verticalSource k l)) (H.keep (System.extend p)) h
  exact ⟨t,a.below,b,c⟩

variable [Group G] [Action G I] [Colored G kind]
variable (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
  (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind)

variable {M : Type 1} [Capacity M] [FitsRows M κ]

theorem wide (e : source f = 1) (H : Holes f M) :
    (ground room two three supply).Wide κ Full := by
  intro d c i
  obtain ⟨t,l,h,u⟩ := cover room e H (bitsPlus c i) d
  exact ⟨t,l,h,fun j k v w => u j (.inr ⟨k,v,w⟩),fun j w => u j (.inl w)⟩

variable {q : Tile P T I kind}

theorem numbered (e : source f = 1) (H : Holes f M)
    (R : Ground.Rows (ground room two three supply) κ q)
    {F : I → κ → Bool} (generic : R.Resolves Full F) (r : Ground.Above q) :
    ∃ h : (quotientFamily room two three supply R F).atD r → P × (T ⊕ P) × Bits (T ⊕ P) κ,
      Function.Injective h :=
  recordBound room two three supply R (wide room two three supply e H) generic r

end Tile
end
end DiagramForcing
#print axioms DiagramForcing.Tile.numbered
#print axioms DiagramForcing.Tile.assign
