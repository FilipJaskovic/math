import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Routes

/-!
Reflection before a boundary and full faithfulness of translations
on the one-letter alphabet. An embedding can change the coefficients
if the boundary is crossed. This section isolates the cases where that
cannot happen.
-/
namespace LiftedIntervals
open LiftedProbe DiagramAlignments HorizontalProbe
open Monoid Data Plan
open LiftedLetters (Symbol Gate ofEntry action DivLetter Entry)
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section
variable {P H : Type 1} [Monoid H] [Step H] {d e : H}
variable {x y z : Cut P d}

namespace Shift
variable (u : Shift d e)

theorem bandBack (h : Band (u.obj x) (u.obj y)) : Band x y := by
  obtain ⟨s,l,t⟩ := h
  change u.val * x.val * _ = u.val * y.val at t
  rw [assoc] at t
  exact ⟨s,l,cancel t⟩

omit [Step H] in
theorem interval {a : Cut P e} (xa : u.obj x ≤ a) (az : a ≤ u.obj z) :
    ∃ y, u.obj y = a := by
  obtain ⟨w,e⟩ := leIff.mp (show (u.obj x).val ≤ a.val from xa)
  change a.val = u.val * x.val * w at e
  rw [assoc] at e
  have l : x.val * w ≤ z.val :=
    (cancelLe u.val).mp (trans (leOfEq e.symm) az)
  exact ⟨⟨_,trans l z.bound⟩,Cut.ext e.symm⟩

variable [Data P H] [Original P H] [Plan P H]

theorem carried {i : Node (u.obj z)} (h : ¬Ended (u.obj z))
    (start : u.obj x ≤ i.cut) : ∃ j, u.carry h j = i := by
  have l : i.cut ≤ u.obj z := leIff.mpr ⟨_,i.route.symm⟩
  obtain ⟨y,ey⟩ := u.interval start l
  have k : y.val * pos P i.level = z.val := by
    apply cancel (x := u.val)
    rw [←assoc]
    exact (congrArg (· * pos P i.level) (congrArg Cut.val ey)).trans i.route
  let j : Node z := ⟨i.level,y,i.op,k,fun t => h (u.ends t)⟩
  refine ⟨j,?_⟩
  cases i
  simp only [j,carry] at *
  subst_vars
  rfl

theorem forwardBack {i j : Node z} (h : ¬Ended (u.obj z))
    (a : (u.carry h i).Follows (u.carry h j)) : i.Follows j := by
  have k := a.path
  change u.val * i.cut.val * hor (inc P a.le) = u.val * j.cut.val at k
  rw [assoc] at k
  exact ⟨a.le,cancel k⟩

variable [Bands H]

theorem typed (p : Symbol x z) : Band x z := by
  cases p with
  | closed b => exact b
  | fresh w =>
    induction w using Quotient.inductionOn with
    | _ p =>
      let m : Node z := p.node
      exact (show Band m.cut z from ⟨_,newPos m.level,m.route⟩).extend p.word

theorem openStable (h : ¬Ended (u.obj z)) (p : Symbol x z) : u.Stable x := by
  obtain ⟨s,l,k⟩ := typed p
  exact u.stableBefore l k h

def entry (h : ¬Ended (u.obj z)) (p : Entry x z) : Entry (u.obj x) (u.obj z) :=
  ⟨u.carry h p.node,u.map p.word⟩

theorem sendEntry (h : ¬Ended (u.obj z)) (p : Entry x z) :
    u.send (Symbol.fresh (ofEntry p)) = Symbol.fresh (ofEntry (u.entry h p)) := by
  have eq : Symbol.fresh (ofEntry p) = action p.word (basis p.node) :=
    (show Symbol.fresh (ofEntry p) = Symbol.fresh
      (ofEntry (Entry.prepend p.word ⟨p.node,ident _⟩)) from by
        simp only [Entry.prepend]
        change Symbol.fresh (ofEntry p) =
          Symbol.fresh (ofEntry ⟨p.node,comp p.word (ident _)⟩)
        rw [compRight])
  rw [eq]
  have l : u.send (action p.word (basis p.node)) =
      action (u.map p.word) (u.send (basis p.node)) :=
    (u.change P).action p.word (basis p.node)
  rw [l,u.stays h]
  change Symbol.fresh (ofEntry (⟨u.carry h p.node,comp (u.map p.word) (ident _)⟩ : Entry (u.obj x) (u.obj z))) = _
  exact congrArg (fun w => Symbol.fresh (ofEntry
    (⟨u.carry h p.node,w⟩ : Entry (u.obj x) (u.obj z)))) (compRight (u.map p.word))

theorem preimageEntry (h : ¬Ended (u.obj z)) (r : Entry (u.obj x) (u.obj z)) :
    ∃ p, u.entry h p = r := by
  cases r with
  | mk i a =>
    obtain ⟨p,rfl⟩ := u.carried (i := i) h (LiftedLetters.Base.steps a)
    let k : Lift (u.obj x) (u.obj p.cut) := a
    have s := (show Band p.cut z from ⟨_,newPos p.level,p.route⟩)
    have b := u.bandBack ((u.band s).extend k)
    obtain ⟨_,l,t⟩ := b
    obtain ⟨f,ef⟩ := u.mapOnto (u.stableBefore l t h) k
    refine ⟨⟨p,f⟩,?_⟩
    unfold entry
    change _ = a at ef
    exact congrArg (fun m => (⟨u.carry h p,m⟩ : Entry (u.obj x) (u.obj z))) ef


theorem meetsBack (h : ¬Ended (u.obj z)) (p q : Entry x z)
    (k : (u.entry h p).meets (u.entry h q)) : p.meets q := by
  obtain ⟨i,a,b,e⟩ := k
  have ai : (u.carry h p.node).Follows i := a
  have l : u.obj (LiftedLetters.Geometry.cut p.node) ≤ (i : Node _).cut :=
    leIff.mpr ⟨_,ai.path.symm⟩
  obtain ⟨j,rfl⟩ := u.carried (i := i) h l
  have c := u.forwardBack h ai
  have d := u.forwardBack (i := q.node) (j := j) h b
  have m := u.openStable h (Symbol.fresh (ofEntry p))
  refine ⟨j,c,d,u.mapInj m ?_⟩
  change u.map (comp p.word (Node.next c)) = u.map (comp q.word (Node.next d))
  rw [mapComp,mapComp,mapNext u h c,mapNext u h d]
  exact e

theorem openInj (h : ¬Ended (u.obj z)) {p q : Symbol x z}
    (k : u.send p = u.send q) : p = q := by
  cases p with
  | closed _ ended => exact False.elim (h (u.ends ended))
  | fresh v =>
    cases q with
    | closed _ ended => exact False.elim (h (u.ends ended))
    | fresh w =>
      induction v using Quotient.inductionOn with
      | _ p =>
        induction w using Quotient.inductionOn with
        | _ q =>
          change u.send (Symbol.fresh (ofEntry p)) = u.send (Symbol.fresh (ofEntry q)) at k
          rw [sendEntry u h,sendEntry u h] at k
          exact congrArg Symbol.fresh
            (Quotient.sound (u.meetsBack h p q (Quotient.exact (Symbol.fresh.inj k))))

theorem openOnto (h : ¬Ended (u.obj z)) (q : Symbol (u.obj x) (u.obj z)) :
    ∃ p : Symbol x z, u.send p = q := by
  cases q with
  | closed _ e => exact False.elim (h e)
  | fresh w =>
    induction w using Quotient.inductionOn with
    | _ q =>
      obtain ⟨p,rfl⟩ := u.preimageEntry h q
      exact ⟨_,u.sendEntry h p⟩

theorem openDiv (h : ¬Ended (u.obj z)) {f : Lift x y} {p : Symbol x z}
    (k : DivLetter (u.map f) (u.send p)) : DivLetter f p := by
  obtain ⟨q,e⟩ := k
  obtain ⟨q',rfl⟩ := u.openOnto h q
  exact ⟨q',u.openInj h (e.trans ((u.change P).action f q').symm)⟩


theorem hasCoeff {p : Symbol x z} (b : Ended z) :
    ∃ c : Lift x (tip z), Gate p (bridge b) c := by
  cases p with
  | closed s k c => exact ⟨c,Gate.cross s k c⟩
  | fresh w =>
    induction w using Quotient.inductionOn with
    | _ p => exact False.elim ((p.node : Node z).notYet b)

theorem gateUnique {p : Symbol x y} {b : Lift y z} {c c' : Lift x z}
    (w : Gate p b c) (v : Gate p b c') : c = c' := by
  cases w; cases v; rfl

theorem sendInj (k : u.val * d = e) {p q : Symbol x z}
    (h : u.send p = u.send q) : p = q := by
  by_cases m : Ended (u.obj z)
  · have b := (u.endsIff k z).mp m
    obtain ⟨c,r⟩ := hasCoeff (p := p) b
    obtain ⟨t,a⟩ := hasCoeff (p := q) b
    have w : Gate (u.send p) (u.map (bridge b)) (u.map c) := (u.change P).survives r
    have y : Gate (u.send q) (u.map (bridge b)) (u.map t) := (u.change P).survives a
    rw [h] at w
    have l := u.mapInj (u.stableExact k x) (gateUnique w y)
    cases l
    exact LiftedLetters.fromCoeff r a
  exact u.openInj m h

theorem sendOnto (k : u.val * d = e) (q : Symbol (u.obj x) (u.obj z)) :
    ∃ p : Symbol x z, u.send p = q := by
  by_cases m : Ended (u.obj z)
  · have b := (u.endsIff k z).mp m
    obtain ⟨c,r⟩ := hasCoeff (p := q) m
    obtain ⟨a,ca⟩ := At.someRep c
    have eq : (u.obj x).val * hor a = (u.obj (tip z)).val :=
      ca.valid.endpt.trans (congrArg Cut.val (u.tipEq b).symm)
    change u.val * x.val * _ = u.val * _ at eq
    rw [assoc] at eq
    have desc : Describes x (tip z) a := ⟨cancel eq, u.stableExact k _ _
      (OldStages.OldSystem.original a) ca.valid.root⟩
    let p : Symbol x z := Symbol.closed (u.bandBack (typed q)) b (lift desc)
    have l : Coeff p a := ⟨_,_,_,Gate.cross _ _ _,ofLift desc⟩
    exact ⟨p,eq_of_heq (sameCoeff rfl rfl (u.coeffMap l) ⟨_,_,_,r,ca⟩)⟩
  exact u.openOnto m q

end Shift
end
end LiftedIntervals
#print axioms LiftedIntervals.Shift.openDiv
#print axioms LiftedIntervals.Shift.sendInj
#print axioms LiftedIntervals.Shift.sendOnto
