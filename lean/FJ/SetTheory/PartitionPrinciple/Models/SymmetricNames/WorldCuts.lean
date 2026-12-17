import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.WorldReading

/-! To name a subset, take a trace on the branches of the
original name. Each retained branch has a marked guard.
The index of the trace needs only the original children and
the old basis. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses
open LiftedProbe (Order)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}

structure Observed (S : Shelf C) (R : Basis P C) (m : P → C)
    (d : Cone P) (on : C → Prop) : Prop where
  marks : ∀ p, on (m p) ↔ d.seen p
  live : ∃ p, d.seen p
  guards : ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C},
    S.old (node ι s x) → ∀ i, enabled on (s i) ↔ R.readGuard d (s i)
  members : ∀ {u v}, S.old u → S.old v → R.MemTest d u v
  equal : ∀ {u v}, S.old u → S.old v → R.EqTest d u v

namespace Observed
variable (a : Observed S R m d on) {u v : Name C}

/-- Extend the measured filter to a predicate on the ambient guard
type. Only the guards occurring in the stock need agree with it. -/
def via (R : Basis P C) (d : Cone P) (c : C) := R.readGuard d (some c)

include a

theorem total : R.realized d (via R d) := by
  rintro (_|c)
  · obtain ⟨p,l⟩ := a.live
    exact ⟨fun _ => ⟨p,l,trivial⟩,fun _ => trivial⟩
  exact Iff.rfl

theorem values (k : S.old u) : val (via R d) u ≈ₜ val on u := by
  induction u with
  | node ι s x ih =>
    have t (i : ι) := (a.total (s i)).trans (a.guards k i).symm
    apply matching.mpr
    constructor
    · rintro ⟨i,v⟩
      exact ⟨⟨i,(t i).mp v⟩,rfl,ih i (S.below k i)⟩
    rintro ⟨i,v⟩
    exact ⟨⟨i,(t i).mpr v⟩,rfl,ih i (S.below k i)⟩

theorem mem (h : S.old u) (k : S.old v) :
    Basis.reads d (R.mem u v) ↔ Member (val on u) (val on v) :=
  (R.mem_truth a.total (a.members h k)).trans
    ⟨Member.respects (a.values h) (a.values k),
      Member.respects (a.values h).symm (a.values k).symm⟩

theorem eq (h : S.old u) (k : S.old v) :
    Basis.reads d (R.eq u v) ↔ val on u ≈ₜ val on v :=
  (R.eq_truth a.total (a.equal h k)).trans
    ⟨fun b => (a.values h).symm.trans (b.trans (a.values k)),
     fun b => (a.values h).trans (b.trans (a.values k).symm)⟩
end Observed

def cut (R : Basis P C) (m : P → C) (s : ι → Option C) (x : ι → Name C)
    (T : ι → P → Prop) :=
  node {r : ι × P // R.live r.2 (s r.1) ∧ T r.1 r.2}
    (fun r => some (m r.val.2)) (fun r => x r.val.1)

def rising (T : ι → P → Prop) := ∀ i, ∀ ⦃p q⦄, p ≤ q → T i p → T i q

variable {T : ι → P → Prop} (a : Observed S R m d on)
    (h : S.old (node ι s x)) {b : S.World on}

theorem entry :
    b ∈ obj on h ↔ ∃ i, enabled on (s i) ∧ b = obj on (S.below h i) := by
  induction b using byName with | m u k =>
  rw [member]
  constructor
  · rintro ⟨⟨i,v⟩,e⟩
    exact ⟨i,v,(same _ _).mpr e⟩
  rintro ⟨i,v,e⟩
  exact ⟨⟨i,v⟩,(same _ _).mp e⟩

include h a in
theorem selected (u : S.old (cut R m s x T)) :
    b ∈ obj on u ↔ ∃ i p, d.seen p ∧ R.live p (s i) ∧ T i p ∧ b = obj on (S.below h i) := by
  refine (entry u).trans ?_
  constructor
  · rintro ⟨⟨⟨i,p⟩,l,z⟩,k,v⟩
    exact ⟨i,p,(a.marks p).mp k,l,z,v⟩
  rintro ⟨i,p,k,l,z,v⟩
  exact ⟨⟨(i,p),l,z⟩,(a.marks p).mpr k,v⟩

include a h in
theorem restrict (u : S.old (cut R m s x T)) :
    Material.sub (obj on u) (obj on h) := by
  intro b f
  obtain ⟨i,p,k,l,_,v⟩ := (selected a h u).mp f
  exact (entry h).mpr ⟨i,(a.guards h i).mpr ⟨_,k,l⟩,v⟩

include a h in
theorem filter (u : S.old (cut R m s x T)) (mono : rising T)
    (f : S.World on → Prop)
    (e : ∀ i, (∃ p, d.seen p ∧ T i p) ↔ f (obj on (S.below h i))) :
    b ∈ obj on u ↔ b ∈ obj on h ∧ f b := by
  constructor
  · intro k
    refine ⟨restrict a h u _ k,?_⟩
    obtain ⟨i,p,g,_,l,rfl⟩ := (selected a h u).mp k
    exact (e i).mp ⟨p,g,l⟩
  rintro ⟨k,v⟩
  obtain ⟨i,g,rfl⟩ := (entry h).mp k
  obtain ⟨p,j,l⟩ := (a.guards h i).mp g
  obtain ⟨q,b,z⟩ := (e i).mpr v
  obtain ⟨r,w,o,t⟩ := d.common _ _ j b
  exact (selected a h u).mpr ⟨i,r,w,R.up o l,mono _ t z,rfl⟩

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.filter
