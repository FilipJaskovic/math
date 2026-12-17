import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWidth

/-! A permutation carrying one old diagram onto another is determined
there by the positions of its labels. Its action elsewhere can be
replaced by that of a permutation in the chosen group. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}


variable {p q t : R.D} {K : Type 1}

theorem replace (t : R.D) (g : permutations N) (a : saved R.a (g • t.val)) :
    ∃ h : R.G, h.val • t.val = g • t.val ∧
      ∀ i, t.val.contains i → h.val • i = g • i := by
  obtain ⟨h,v,e⟩ := R.req.2.1 _ t.ok _ a ⟨g,rfl⟩
  refine ⟨⟨h,v⟩,e,?_⟩
  rintro i ⟨z,k⟩
  have b : Tile.puts (h • t.val) z (h • i) := (Tile.moved h _ z _).mpr k
  rw [e] at b
  exact Tile.single _ b ((Tile.moved g _ _ _).mpr k)

open Ground
variable [Capacity M]

theorem copies (c : Copies S.ground K p.val t.val) (u : ∀ i, c.perm i • t.val ≤ q.val) :
    ∃ a : Copies R.ground K p t, (∀ i, a.perm i • t ≤ q) ∧
      ∀ i j, t.val.contains j → (a.perm i).val • j = c.perm i • j := by
  have ok i := replace t (c.perm i) (down q (u i))
  let b i := Classical.choose (ok i)
  have r i : (b i).val • t.val = c.perm i • t.val := (Classical.choose_spec (ok i)).1
  have e i := (Classical.choose_spec (ok i)).2
  have m i : R.sites.Fix p (b i) := by
    apply fixedAt.mpr
    intro j h
    exact (e i j (S.ground.mono c.root h)).trans (c.fixed i j h)
  have k i j (n : i ≠ j) : R.sites.Separated p (b i • t) (b j • t) := by
    apply separate.mpr
    rw [carriesD,carriesD,r,r]
    exact c.apart i j n
  refine ⟨⟨b,c.root,m,k⟩,fun i => ?_,e⟩
  change (b i).val • t.val ≤ q.val
  rw [r]
  exact u i

theorem repeats (hp : Full p) (hq : Full q) (a : Along p q) :
    Repeats R.ground M p q Full := by
  have c : Repeats S.ground M p.val q.val Tile.Full :=
    Final.repeats hp hq a S.D.rich S.D.A.proper
  intro t h e n
  obtain ⟨u,k⟩ := c t.val h e (fun g => n (eqD g))
  obtain ⟨v,w,_⟩ := copies (p:=p) (q:=q) (t:=t) u k
  exact ⟨v,w⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.repeats
