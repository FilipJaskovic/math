import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.ProbeHeights

/-! Compare words within a single letter, before it and after it.
For different heads the first exit splits the comparison into two. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

namespace Probe
open Element (original originalLE isOld)
variable {T S : Type 1} [Monoid T] [Symbols T S] [Joins T]
  {p q : S} {r x y : T} {u v z : Element T S} {w : T → Weight}

variable (a : Sound w)
theorem oldOld (e : original S x ≤ original S y) (n : ¬original S y ≤ original S x) :
    Gap (value a) (original S x) (original S y) := by
  obtain ⟨b,h,k,g⟩ := a (originalLE.mp e) (fun l => n (originalLE.mpr l))
  refine ⟨b,h,by rw [existing,existing]; exact k,?_⟩
  intro u l d
  obtain ⟨t,i,j,c⟩ := toOld a l
  exact Rat.le_trans c (g _ j (fun m => d (trans i (originalLE.mpr m))))

theorem insideGap (k : ¬Step.b ≤ u) (l : ¬Step.b ≤ v)
    (g : Gap (value a) u v) (p : S) :
    Gap (value a) (letter T p*u) (letter T p*v) := by
  obtain ⟨b,t,f,c⟩ := g
  let B := box a p
  have m := B.enabled
  refine ⟨B.d*b,Rat.mul_nonneg (Rat.le_of_lt m) t,?_,?_⟩
  · rw [fresh _ _ k,fresh _ _ l]
    change B.u+B.d*(value a u).height + _ < B.u+B.d*(value a v).height
    have d := Rat.mul_lt_mul_of_pos_left f m
    rw [Rat.mul_add] at d
    grind
  intro r e n
  have h : Keeps (letter T p) r := by
    apply Classical.byContradiction
    intro s
    obtain ⟨x,o,d,_⟩ := offLetter a ⟨_,l,rfl⟩ e s
    exact n (trans o (trans d (append _ _)))
  obtain ⟨r,d,rfl⟩ := h
  have c' := c r ((cancelLe _).mp e) (fun z => n ((cancelLe _).mpr z))
  rw [fresh _ _ d]
  change min _ (B.d * (value a r).cost) ≤ B.d*b
  have q := Rat.mul_le_mul_of_nonneg_left c' (Rat.le_of_lt m)
  grind

theorem oldNew (k : ¬Step.b ≤ v) (e : original S x ≤ letter T p*v) :
    Gap (value a) (original S x) (letter T p*v) := by
  let B := box a p
  have t : Keeps (letter T p) (letter T p*v) := ⟨_,k,rfl⟩
  have q := t.divisor (sym _) (old _) e
  have g := B.bound x q
  have o := B.enabled
  refine ⟨max B.d (B.cap-(w x).height),by grind,?_,?_⟩
  · rw [existing,fresh _ _ k]
    change _ < B.u + B.d * (value a v).height
    have y := Rat.mul_pos o (value a v).pos
    have l := B.room
    grind
  intro r l n
  by_cases z : Keeps (letter T p) r
  · obtain ⟨s,h,rfl⟩ := z
    rw [fresh _ _ h]
    have d := Rat.mul_le_mul_of_nonneg_left (value a s).bounded (Rat.le_of_lt o)
    rw [Rat.mul_one] at d
    change min _ (B.d * (value a s).cost) ≤ _
    grind
  obtain ⟨y,u,r',m⟩ := offLetter a t l z
  obtain ⟨_,⟨b,rfl⟩,i,j,c⟩ := Step.directed (old _) (old _) (sym _) q r'
  have h := a.strict (originalLE.mp i) (originalLE.mp j)
    (fun d => n (trans u (originalLE.mpr d)))
  have w' := B.bound b c
  grind


theorem newOld (k : ¬Step.b ≤ v) (e : letter T p*v ≤ original S y) :
    Gap (value a) (letter T p*v) (original S y) := by
  let B := box a p
  let g := coefficient T p
  have d : g ≤ y := originalLE.mp (trans (leOfEq (Element.crossing p).symm)
    (atOld (sym p) (old _) (trans (append _ _) e)))
  have z : ∃ b : Rat, 0 ≤ b ∧ (w g).height + b ≤ (w y).height ∧ Covers w g y b := by
    by_cases f : y ≤ g
    · rw [Order.antisymm d f]
      exact ⟨0,Rat.le_refl,by grind,fun _ m n => (n m).elim⟩
    obtain ⟨b,l,n,r⟩ := a d f
    exact ⟨b,l,Rat.le_of_lt n,r⟩
  obtain ⟨b,l,n,r⟩ := z
  have s := B.nonneg
  refine ⟨max B.c b,by grind,?_,?_⟩
  · rw [existing,fresh _ _ k]
    change B.u+B.d*(value a v).height + _ < _
    have h : B.u + B.d + B.c < (w g).height := B.last
    have t := Rat.mul_lt_mul_of_pos_left (value a v).small B.enabled
    rw [Rat.mul_one] at t
    grind
  intro z t m
  obtain ⟨x,u,f,c⟩ := toOld a t
  by_cases q : x ≤ g
  · have z' := B.charge x q (fun b => m (trans u (trans b (append _ _))))
    grind
  have l' := r _ f q
  grind

theorem all (i : Nat) (v : Element T S) (n : Step.length v < i)
    (u : Element T S) (h : u ≤ v) (s : ¬v ≤ u) : Gap (value a) u v := by
  induction i generalizing v u with
  | zero => exact False.elim (Nat.not_lt_zero _ n)
  | succ i ih =>
    rcases anyForm v with ⟨y,rfl⟩|⟨p,v,k,rfl,g⟩
    · rcases anyForm u with ⟨x,rfl⟩|⟨p,u,l,rfl,_⟩
      · exact oldOld a h s
      exact newOld a l h
    by_cases t : Keeps (letter T p) u
    · obtain ⟨u,l,rfl⟩ := t
      exact insideGap a l k (ih v (Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ n))
        u ((cancelLe _).mp h) (fun m => s ((cancelLe _).mpr m))) _
    rcases anyForm u with ⟨x,rfl⟩|⟨q,u,l,rfl,_⟩
    · exact oldNew a k h
    obtain ⟨z,b,c,_⟩ := offLetter a ⟨_,k,rfl⟩ h t
    exact Gap.trans (newOld a l b) (oldNew a k (trans c (append _ _)))

theorem sound : Sound (value (S := S) a) :=
  fun {_ _} h n => all a _ _ (Nat.lt_succ_self _) _ h n

attribute [local instance] Request.plan Request.stage
include a in
omit [Symbols T S] in
theorem extension {P : Type 1} [Order P] [Mul P] [System P T] (D : Request P T) :
    ∃ v, Sound v ∧ Lasts D.out.low w v :=
  ⟨_,sound a,stays a _ (fun _ => rfl)⟩

end Probe
end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Probe.sound
#print axioms DiagramStage.Heights.Probe.extension
