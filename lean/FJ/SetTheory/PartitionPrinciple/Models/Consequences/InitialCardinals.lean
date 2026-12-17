import FJ.SetTheory.PartitionPrinciple.Models.Consequences.OrdinalCodes
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InitialCardinal

/-! The actual ordinal at the ground cut remains initial. The argument
applies to all ground cardinalities strictly above the chain bound.
Neither the initial ordinal nor any of its predecessors needs to be
regular or closed under countable sequences. -/
namespace DiagramStage.Construction
open CountableGround Event SymmetricTree Tree Event.Stage
open Material Material.Cardinals
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

namespace Setup.Suborder.Frame.Old
variable {S : Setup μ N} {R : Frame S} {e : State R.D R.I}
open Zermelo (earlier)
variable {A B L : Type 1}

/-- The ground cut for A, interpreted as a von Neumann ordinal. -/
def cardinal (h : Good R e) (A : Type 1) := h.read.num (initialPoint A)

def Initial {V : Type 2} [Language V] [Sets V] (z : V) :=
  IsOrdinal z ∧ WO z ∧ ∀ y, y ∈ z → ¬z ≼ y

private theorem intoCut (R : Frame S) (a : A) (u : Size (Prior earlier a) B) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)], carrier h B ≼ h.read.num a) := by
  obtain ⟨f,k⟩ := u
  let r (b : B) (i : A) := (f b).val = i
  apply ((grid R r).and ((Possible.haveAt a).and
    (Possible.each fun b => Possible.haveAt (f b).val))).map
  rintro e ⟨v,d,t⟩ h _
  let G := h.read.see (tableName R r)
  have g (b : B) (p : has e b) : edge G (h.read.num b) (h.read.num (f b).val) :=
    (v.read h p (t b p)).mpr rfl
  have m (b : B) (p : has e b) : h.read.num (f b).val ∈ h.read.num a :=
    h.read.lt v.right.toDigits d (t b p) (f b).property
  obtain ⟨w,s,l⟩ := formTable (carrier h B) (h.read.num a) (p:=edge G)
    (fun x y => .edge (.param _) x y)
  have read {x y} (b : edge w x y) : ∃ j : B, has e j ∧
      x = h.read.num j ∧ y = h.read.num (f j).val := by
    obtain ⟨x',y',z⟩ := (l ..).mp b
    obtain ⟨j,p,rfl⟩ := (h.read.hasNumber v.left _).mp x'
    obtain ⟨i,q,_,rfl⟩ := (members h v.right.toDigits d _).mp y'
    have c : (f j).val = i := (v.read h p q).mp z
    exact ⟨j,p,rfl,congrArg h.read.num c.symm⟩
  refine ⟨w,s,⟨⟨?_,fun _ _ b => ((l ..).mp b).2.1,?_⟩,?_⟩⟩
  · intro x
    refine ⟨fun a => ?_,fun ⟨_,b⟩ => ((l ..).mp b).1⟩
    obtain ⟨i,p,rfl⟩ := (h.read.hasNumber v.left _).mp a
    exact ⟨_,(l ..).mpr ⟨a,m i p,g i p⟩⟩
  · intro x y z b c
    obtain ⟨i,p,rfl,rfl⟩ := read b
    obtain ⟨j,q,o,rfl⟩ := read c
    rw [h.read.num_inj v.left.toDigits p q o]
  intro x y z b c
  obtain ⟨i,p,rfl,rfl⟩ := read b
  obtain ⟨j,q,rfl,o⟩ := read c
  rw [k (Subtype.ext (h.read.num_inj v.right.toDigits (t _ p) (t _ q) o))]

theorem cutSize (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
      cardinal h A ≈ₛ carrier h A) := by
  have b := initialPoint_spec A
  apply ((intoCut R _ b.contains).and
    ((translate R (P:=fun i => earlier i (initialPoint A)) b.fits).and
    ((digitTest R.C (A → Prop)).and (Possible.haveAt (initialPoint A))))).map
  rintro e ⟨f,g,v,t⟩ h _
  exact ⟨g h _ (fun y a => (members h v t y).mp a),f h⟩

theorem initialOfComparisons (R : Frame S) (A : Type 1)
    (no : ∀ B : Type 1, ¬Size B A → Possible (fun e => ∀ h : Good R e,
      ∀ [Sets (R.V e)] [Base (R.V e)], ¬carrier h A ≼ carrier h B)) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      Initial (cardinal h A) ∧ cardinal h A ≈ₛ carrier h A) := by
  let a := initialPoint A
  have test := Possible.each (D:=R.D) (I:=R.I) fun i : A → Prop =>
    Possible.given fun w : earlier i a =>
      (no _ ((initialPoint_spec A).small i w)).and
        (translate R (P:=fun j => earlier j i) (Size.same _))
  apply (test.and ((cutSize R A).and ((Possible.haveAt a).and
    ((digitTest R.C (A → Prop)).and (listTest R.C A))))).map
  rintro e ⟨t,c,u,d,l⟩ h _ _
  have q := c h
  refine ⟨⟨⟨transitiveNum h d u,?_⟩,?_,?_⟩,q⟩
  · intro x b
    obtain ⟨i,k,_,rfl⟩ := (members h d u x).mp b
    exact transitiveNum h d k
  · exact (show WO (carrier h A) from ⟨_,h.read.order l⟩).down q.fwd
  intro y b g
  obtain ⟨i,k,w,rfl⟩ := (members h d u y).mp b
  obtain ⟨no,z⟩ := t _ k w
  exact no h (q.bwd.trans (g.trans (z h _ (fun x m => (members h d k x).mp m))))

theorem initialPreserved [Capacity L] (R : Frame S) (r : Size L ArraySize.K)
    (n : ¬Size L A) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)],
      Initial (cardinal h A) ∧ cardinal h A ≈ₛ carrier h A) :=
  initialOfComparisons R A fun _ b =>
    (preserves R r b n).map fun _ t h _ _ => t h

/-- Comparison with any other retained ground size is reflected as
well as preserved when the source is above the chain bound. -/
theorem compareAbove [Capacity L] (R : Frame S) (r : Size L ArraySize.K)
    (n : ¬Size L A) (B : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)],
      (carrier h A ≼ carrier h B ↔ Size B A)) := by
  by_cases k : Size B A
  · exact (le R k).map fun _ f h _ => ⟨fun _ => k,fun _ => f h⟩
  exact (preserves R r k n).map fun _ f h _ =>
    ⟨fun u => (f h u).elim,fun v => (k v).elim⟩

#print axioms initialPreserved

end Setup.Suborder.Frame.Old
end
end DiagramStage.Construction
