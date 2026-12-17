import FJ.SetTheory.PartitionPrinciple.Models.Consequences.StreamTable
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundSuccessor
import FJ.SetTheory.PartitionPrinciple.Cardinals.Homogeneous

/-! The first uncountable size in the selected model. It is not enough
that proper segments of the old length are countable. We also rule out
a new enumeration by retaining a missed value for each old sequence. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}

open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}

open Material Material.Cardinals
open Material.Language (pair pair_eq)
namespace Old
variable {A B L : Type 1}


theorem le (R : Frame S) (b : Size B A) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)], carrier h A ≼ carrier h B) := by
  apply ((listTest R.C A).and (translate R (b.sub (fun _ => True)))).map
  rintro e ⟨v,t⟩ h _
  apply t h
  intro z d
  obtain ⟨a,u,k⟩ := (h.read.hasNumber v z).mp d
  exact ⟨a,u,trivial,k⟩

theorem stable (R : Frame S) (b : Size A (GroundOmega → A)) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      functions (Stream.naturals h) (carrier h A) ≈ₛ carrier h A) := by
  apply ((Stream.standard R).and ((indexed R A).and (le R b))).map
  rintro e ⟨s,v,k⟩ h _ _
  exact ⟨((s.equalIndices h).functions (.refl _)).fwd.trans ((v.size h).trans (k h)),
    const_le (s.omegaModel h).inh _⟩

theorem successorLe (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
      successor h A ≼ carrier h (AboveSize A)) := by
  let P (x : A → Prop) := ∃ i : AboveSize A, i.key = x
  have b : Size (AboveSize A) (Subtype P) :=
    (Size.same _).image (fun i => ⟨i.key,i,rfl⟩)
      (fun ⟨_,i,u⟩ => ⟨i,Subtype.ext u⟩)
  apply ((next R A).and (translate R b)).map
  rintro e ⟨v,t⟩ h _
  apply t h
  intro z d
  obtain ⟨a,u,k⟩ := (v.mem h z).mp d
  exact ⟨a.key,v.keep a u,⟨a,rfl⟩,k⟩

omit [ArraySize] [DiagramStage.Index μ] [Columns μ] in
theorem misses (f : GroundOmega → GroundOmegaOne) : ∃ i, ∀ n, f n ≠ i := by
  apply Classical.byContradiction
  intro u
  apply AboveSize.tooLarge GroundOmega
  apply (Size.same _).image f
  intro i
  exact Classical.byContradiction fun k => u ⟨i,fun n h => k ⟨n,h⟩⟩

theorem uncountable (R : Frame S) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      ¬carrier h GroundOmegaOne ≼ Stream.domain h) := by
  let a := Classical.choose Paper.omegaInOne (ULift.up.{1} 0)
  have d := Possible.each (D:=R.D) (I:=R.I) fun f => Possible.choose (misses f)
  apply ((streams R GroundOmegaOne).and ((Possible.haveAt a).and d)).map
  rintro e ⟨v,k,t⟩ h _ _ w
  obtain ⟨_,s,b⟩ := asSubset w
  obtain ⟨_,r,j,l⟩ := b.symm.bij
  have c : Inh (carrier h GroundOmegaOne) := ⟨_,(h.read.hasNumber v.letters _).mpr ⟨_,k,rfl⟩⟩
  obtain ⟨z,m,q,o⟩ := redirect s ⟨_,r,j.toMaps,l⟩ c
  obtain ⟨f,u,g⟩ := v.represented h (z:=z) (mem_functions.mpr ⟨m,q⟩)
  obtain ⟨i,p,y⟩ := t f u
  obtain ⟨x,g'⟩ := o _ ((h.read.hasNumber v.letters _).mpr ⟨_,p,rfl⟩)
  obtain ⟨n,rfl⟩ := (v.nums.mem_domain h _).mp (q.src g')
  exact y n (h.read.num_inj v.letters.toDigits (v.entries f u n) p (q.val (g n) g'))

theorem leSuccessor (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
      carrier h (AboveSize A) ≼ successor h A) := by
  let t (i : AboveSize A) := digit (C:=R.C) i.key
  let r := Event.Stage.graph (fun _ : AboveSize A => True) (fun _ => none) digit t
  have old : R.names.old r := by
    constructor
    · exact ⟨[],fun g _ => swapGraph (a:=id) (g:=g) (U:=fun _ : AboveSize A => True)
        (s:=fun _ => none) (x:=digit) (y:=t)
        (fun _ s => ⟨s,rfl,move_constant _ _,move_constant _ _⟩)
        (fun i s => ⟨i,s,rfl⟩)⟩
    exact fun _ => HS_pair _ (HS_constant _ _) (HS_constant _ _)
  apply ((next R A).and ((listTest R.C (AboveSize A)).and
    (Event.Stage.available (fun _ : AboveSize A => True) (fun _ => none) digit t))).map
  rintro e ⟨v,l,a⟩ h _
  have m (x y) := h.read.edges a old x y
  refine Injection.cleaned (r:=h.read.see r) ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    refine (h.read.hasNumber l x).trans ?_
    constructor
    · rintro ⟨i,k,rfl⟩
      exact ⟨_,(m ..).mpr ⟨i,k,trivial,trivial,rfl,rfl⟩⟩
    rintro ⟨y,b⟩
    obtain ⟨i,k,_,_,c,_⟩ := (m ..).mp b
    exact ⟨i,k,c⟩
  · intro x y b
    obtain ⟨i,k,_,_,_,c⟩ := (m ..).mp b
    exact (v.mem h _).mpr ⟨i,k,c⟩
  · intro x y z b c
    obtain ⟨i,k,_,_,rfl,rfl⟩ := (m ..).mp b
    obtain ⟨j,l',_,_,d,rfl⟩ := (m ..).mp c
    rw [h.read.num_inj l.toDigits k l' d]
  intro x y z b c
  obtain ⟨i,k,_,_,rfl,rfl⟩ := (m ..).mp b
  obtain ⟨j,l',_,_,rfl,d⟩ := (m ..).mp c
  rw [AboveSize.ext (h.read.num_inj v.rank.toDigits (v.keep _ k) (v.keep _ l') d)]

theorem transfer (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
      carrier h (AboveSize A) ≈ₛ successor h A) :=
  ((leSuccessor R A).and (successorLe R A)).map fun _ ⟨b,c⟩ h _ => ⟨b h,c h⟩

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
