import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortQueries

/-! The lookup along a wellorder does not increase the branching
bound. This also gives the bound for a comparison program. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open DiagramStage.Construction CountableGround.Closure
noncomputable section
variable {M I κ A X : Type 1}

open Query (Short)

theorem lookupShort [Capacity M] (o : Query.Orders M) {s : M → Query I κ}
    (h : ∀ i, Short M (s i)) (i x : M) : Short M (o.atCode s i x) := by
  induction i using o.wf.induction generalizing x with
  | h i ih =>
    have each (y : M) : Short M (o.free s i (fun j _ => o.atCode s j) y) :=
      (h y).both (.all ((Size.same M).sub _) (fun j => (ih j.val j.property y).neg))
    rw [o.unfolds]
    exact ((each x).both (.all (Size.same M) (fun y => (each y).neg.either .fact))).either
      (.both .fact (.all (Size.same M) (fun y => (each y).neg)))

variable {D W Z : Type 1} [Order D]
structure Brief (b : Book I κ D W M) : Prop where
  allowed : Size M (Subtype b.allow)
  links : ∀ s r v w, Short M (b.link s r v w)
  stamps : ∀ r w m, Short M (b.stamp r w m)

structure Little (a : Recipe I κ D M) : Prop where
  pos : Size M D
  vertices : Size M (Vertex D)
  route : ∀ v n s, Short M (a.route v n s)

variable {a : Recipe I κ D M} {b : Book I κ D W M} {e : Book I κ D Z M}
  [Capacity M]

namespace Brief

omit [Order D] in
theorem localRead (u : Brief b) (r : D) (w : W) (s : D) (x : Option M) :
    Short M (b.localRead r w s x) := by
  cases x with
  | none => exact (.neg (.any u.allowed (fun _ => u.links ..)))
  | some m => exact .any u.allowed (fun _ => (u.links ..).both (u.stamps ..))

theorem bound (u : Brief b) (h : Little a) (r : D) (w : W) (v : Vertex D) (m : M) :
    Short M (b.rank a r w v m) := by
  have path (t : Nat → Option M) : Short M (b.pathRead a r w v t) :=
    .everyNat (fun i => .any h.pos (fun s =>
      (h.route v i s).both (u.localRead r w s (t i))))
  have exactAt : Short M (b.exactAt r w v) :=
    ((u.links ..).both .fact).both (.all h.pos (fun _ =>
      (.agrees (.any u.allowed (fun _ => u.links ..)))))
  exact exactAt.both (.any (Size.same M).option.seq (fun t => (path t).both .fact))

theorem assign (u : Brief b) (z : Brief e) (h : Little a) (r : D) (w : W) (v : Z) :
    Short M (a.assign b e r w v) := by
  refine .any h.vertices (fun y => .any (Size.same M) (fun m =>
    .any (Size.same M) (fun n => (u.bound h r w y m).both ((z.bound h r v y n).both ?_))))
  exact lookupShort _ (fun _ => .any z.allowed (fun _ => z.bound h ..)) _ _

end Brief
end
end DiagramForcing
#print axioms DiagramForcing.Brief.assign
