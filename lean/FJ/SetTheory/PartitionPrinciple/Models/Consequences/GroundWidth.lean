import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PaperSystem
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.GroundSuccessor
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PowerRestriction

/-! Proposition 16.2 for a given ground alphabet L. A single supported name
for the incidence relation gives a pair of rows that agree on all columns.
The selection keeps this pair for each proposed injection. -/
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


/-- The only counting input to the upper bound. A list of short names,
one for each column in L, can be coded by an element of A. -/
def RowCount (μ L A : Type 1) [ArraySize] :=
  ∀ ⦃I : Type 1⦄, Size μ I → Size A (L → Bits.Short I ArraySize.K)

omit [DiagramStage.Index μ] in
theorem subsetsCount [PowerBound μ] [Capacity ArraySize.K]
    (r : Pairing L) (b : Size L ArraySize.K) : RowCount μ L (L → Prop) := by
  have u : Size (L → Prop) μ := (Paper.powerMono b).under PowerBound.power
  exact fun _ w => Bits.count (Size.same _) r b (u.under ((w.bits Columns.length).option))

variable {x : R.Point}

def entry (x : R.Point) (a : AboveSize A) (i : L) :=
  R.run.basis.mem (Tree.pair none (digit a.key) (digit i)) x

theorem fixed (k : fixes p x) (a : AboveSize A) (i : L) :
    Ground.Invariant p (entry x a i) := by
  intro g t m v
  have j : move g (Tree.pair none (digit (C:=R.C) a.key) (digit i)) ≈ₜ
      Tree.pair none (digit a.key) (digit i) := by
    rw [move_pair]
    exact pair_match (move_constant _ _) (move_constant _ _)
  exact ((atoms R.ground ArraySize.K).mem_move atoms_move j (k g t)).mpr v

theorem collision (b : RowCount μ L A) (k : fixes p x) :
    ∃ a c : AboveSize A, a ≠ c ∧ Equates (Marked.bare R.ground ArraySize.K p)
      (entry (L:=L) x a) (entry x c) := by
  apply Classical.byContradiction
  intro n
  apply AboveSize.tooLarge A
  apply (b (siteCount p)).via (fun a i => Ground.codeAt p (entry x a i))
  intro y z e
  exact Classical.byContradiction fun v => n ⟨y,z,v,fun _ t i =>
    Ground.equalCodes (fixed k y i) (fixed k z i) (congrFun e i) t.dia⟩

def repeated (x : R.Point) (L A : Type 1) (e : State R.D R.I) :=
  ∃ m a c, (R.run.filter e).seen m ∧ has e (a : AboveSize A) ∧ has e c ∧ a ≠ c ∧
    Equates m (entry (L:=L) x a) (entry x c)

theorem retain (R : Frame S) (b : RowCount μ L A) :
    Possible (fun e => ∀ x, Used R.names e x → repeated x L A e) := by
  apply liftName
  intro x u
  have d : Event.dense (fun m : R.P => Full m.dia ∧ fixes m.dia x) := fullSupport u
  have a (m : R.P) (w : fixes m.dia x) : Possible (fun e : State R.D R.I =>
      ∃ i j : AboveSize A, has e i ∧ has e j ∧ i ≠ j ∧ Equates m (entry (L:=L) x i) (entry x j)) := by
    obtain ⟨i,j,n,t⟩ := collision b w
    apply ((Possible.haveAt i).and (Possible.haveAt j)).map
    exact fun _ z => ⟨i,j,z.1,z.2,n,t.up (Ground.bareBelow Order.rfl)⟩
  apply ((R.run.meet _ d).and (Possible.each fun m => Possible.given (a m))).map
  rintro _ ⟨⟨m,y,z,_,f⟩,v⟩
  obtain ⟨i,j,g⟩ := v m y f
  exact ⟨m,i,j,z,g⟩

theorem read (h : Good R e) (n : Next R A e) (l : ListTest R.C L e)
    (u : Used R.names e x) {a : AboveSize A} {i : L} (v : has e a) (w : has e i) :
    SymmetricTree.Basis.reads (R.run.filter e) (entry x a i) ↔
      edge (h.read.see x) (h.read.num a.key) (h.read.num i) := by
  have t := h.read.tag n.rank.toDigits (n.keep a v)
  have s := h.read.tag l.toDigits w
  refine (h.read.belongs (t.pair s h.read.shape) u).trans ?_
  rw [h.read.two t s]
  exact Iff.rfl

theorem tooLarge (h : Good R e) (n : Next R A e) (l : ListTest R.C L e)
    (t : ∀ x, Used R.names e x → repeated x L A e) [Sets (R.V e)] [Base (R.V e)] :
    ¬successor h A ≼ Sets.power (carrier h L) := by
  intro b
  obtain ⟨z,s⟩ := (powerRows ..).mp b
  obtain ⟨x,u,rfl⟩ := h.read.total z
  obtain ⟨m,a,c,y,v,w,j,k⟩ := t x u
  have eq : h.read.num a.key = h.read.num c.key := by
    apply s _ _ ((n.mem h _).mpr ⟨_,v,rfl⟩) ((n.mem h _).mpr ⟨_,w,rfl⟩)
    intro z v₀
    obtain ⟨i,o,rfl⟩ := (h.read.hasNumber l _).mp v₀
    rw [←read h n l u v o,←read h n l u w o]
    constructor
    · rintro ⟨d,f,b⟩
      obtain ⟨q,g,r,p⟩ := (R.run.filter e).common _ _ y f
      exact ⟨q,g,(k q r i).mp (Value.stronger _ p b)⟩
    rintro ⟨d,f,b⟩
    obtain ⟨q,g,r,p⟩ := (R.run.filter e).common _ _ y f
    exact ⟨q,g,(k q r i).mpr (Value.stronger _ p b)⟩
  exact j (AboveSize.ext (h.read.num_inj n.rank.toDigits (n.keep _ v) (n.keep _ w) eq))

theorem powerUpper (R : Frame S) (b : RowCount μ L A) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      ∀ {T : R.V e}, WO T → T ≼ Sets.power (carrier h L) → T ≼ carrier h A) := by
  apply ((next R A).and ((listTest R.C L).and (retain R b))).map
  rintro e ⟨n,l,t⟩ h _ _ T w u
  exact n.bound h w (fun v => tooLarge h n l t (v.trans u))

theorem powerWidth [PowerBound μ] [Capacity ArraySize.K] (R : Frame S) (r : Pairing L) (b : Size L ArraySize.K) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      Width (Sets.power (carrier h L)) (carrier h (L → Prop))) := by
  apply ((powerUpper R (subsetsCount r b)).and
    ((listTest R.C (L → Prop)).and (subsets R L))).map
  rintro e ⟨u,k,a⟩ h _ _
  exact ⟨⟨_,h.read.order k⟩,a h,u h⟩

/-- The long-power calculation with the actual list of ground subsets as
the wellordered factor, for any one prescribed ground length. -/
theorem longPower [PowerBound μ] [Capacity ArraySize.K] (R : Frame S) (r : Pairing L) (b : Size L ArraySize.K) :
    Possible (fun e => ∀ h : Good R e, Family R e →
      ∀ [Sets (R.V e)] [Base (R.V e)],
      Material.Cardinals.Basis (h.sort false) (h.sort true) →
      Width (Sets.power (carrier h L)) (carrier h (L → Prop)) ∧
      functions (carrier h L) (h.sort true) ≈ₛ Sets.power (carrier h L) ∧
      functions (carrier h L) (h.sort false) ≈ₛ Sets.power (carrier h L) ∧
      Sets.power (carrier h L) ≈ₛ carrier h (L → Prop) ⊗ h.sort false) := by
  apply ((powerWidth R r b).and ((Alphabet.ready R).and ((listTest R.C L).and
    (translate R (P := fun _ : ArraySize.K => True) (b.sub _))))).map
  rintro e ⟨q,a,l,d⟩ h f _ _ t
  have j : Alphabet.carrier h ≼ carrier h L := by
    apply d h
    intro z v
    obtain ⟨k,y,m⟩ := (h.read.hasNumber a.base z).mp v
    exact ⟨k,y,trivial,m⟩
  obtain ⟨_,w,y,z,u⟩ := (a.laws h f t).scale (carrier h L) ⟨_,h.read.order l⟩ j
  exact ⟨q h,y,z,u.trans ((w.unique (q h)).prod (Same.refl _))⟩

end Old

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
