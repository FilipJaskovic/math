import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ReadingQuery

/-! A ground query for the assignment graph. Neither an enumeration
of occupied records nor a representative of an equivalence class is
used as a parameter in the syntax. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {D G M Ω W Z : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
  [Action G Ω] {S L : Display G Ω D M} {X : Names S W} {Y : Names L Z}
  {F : I → κ → Bool} {u : Ω}

namespace Recipe

variable (a : Recipe I κ D M) (b : Book I κ D W M) (d : Book I κ D Z M)

def assign (r : D) (w : W) (z : Z) :=
  Query.any (Vertex D) fun v => Query.any M fun m => Query.any M fun n =>
    (b.rank a r w v m).both
      ((d.rank a r z v n).both (a.order.atCode (d.occupied a v) m n))

namespace Correct
variable {a : Recipe I κ D M} {b : Book I κ D W M} {d : Book I κ D Z M}
    {c : Coding G Ω D M} (ok : a.Correct F c u)
    (p : b.Correct F X u) (t : d.Correct F Y u)
include ok t

theorem lookup_iff (v : Vertex D) (m n : M) :
    (a.order.atCode (d.occupied a v) m n).holds F ↔
      c.slots.next ((c.code L u).used v) m = n := by
  obtain ⟨r,o,k,g,h⟩ := ok.slots
  rw [h,g]
  let q : ∀ x, Rule (fun _ : PUnit.{2} => F) (fun _ => (c.code L u).used v x) :=
    fun x => ⟨d.occupied a v x,fun _ => t.used_iff ok v x⟩
  exact Rule.enum_correct (V:=fun _ => (c.code L u).used v) r o q k PUnit.unit m n

include p
theorem assign_iff (r : D) (w : W) (z : Z) :
    (a.assign b d r w z).holds F ↔ c.phi X Y u r w z := by
  constructor
  · rintro ⟨v,m,n,h⟩
    rw [Query.holds_both,Query.holds_both,p.rank_iff ok,t.rank_iff ok,
      ok.lookup_iff t] at h
    obtain ⟨⟨x,hx,ex,rfl⟩,⟨y,hy,ey,rfl⟩,k⟩ := h
    subst v
    exact ⟨x,y,hx,hy,ey,k.symm⟩
  rintro ⟨x,y,hx,hy,ey,k⟩
  exact ⟨_,_,_,Query.holds_both.mpr ⟨(p.rank_iff ok ..).mpr ⟨x,hx,rfl,rfl⟩,
    Query.holds_both.mpr ⟨(t.rank_iff ok ..).mpr ⟨y,hy,ey,rfl⟩,
      (ok.lookup_iff t ..).mpr k.symm⟩⟩⟩

end Correct
end Recipe
end
end DiagramForcing
#print axioms DiagramForcing.Recipe.Correct.assign_iff
