import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Reflection

/-!
An exact shift is an isomorphism onto its interval. We verify this
first on unnormalized words so that reflecting a crossing never
depends on an assumption that normalization preserves length.
-/
namespace ProbeWords
open Word Alphabet Laws
variable {X Y : Type 1} [Alphabet X] [Alphabet Y]
variable {x y z : X}

theorem steps [LE X] [LetterRules X] (w : Word x y) : x ≤ y := by
  induction w with
  | last f => exact LetterRules.oldLe f
  | more p _ ih => exact LetterRules.step (LetterRules.newLe p) ih

namespace Change
variable (F : Change X Y)

def raw : {x : X} → Word x y → Word (F.obj x) (F.obj y)
  | _, last f => last (F.arrow f)
  | _, more p w => more (F.symbol p) (raw w)

theorem rawLen (w : Word x y) : len (F.raw w) = len w := by
  induction w with
  | last => rfl
  | more p w ih => rw [raw,len,len,ih]

theorem rawPre (f : Old x y) (w : Word y z) :
    F.raw (pre f w) = pre (F.arrow f) (F.raw w) := by
  cases w with
  | last h => simp only [pre,raw,F.compose]
  | more p w => simp only [pre,raw,F.action]

variable [LE Y]

structure Exact : Prop where
  inject : ∀ {x y}, F.obj x = F.obj y → x = y
  cover : ∀ {x z t}, F.obj x ≤ t → t ≤ F.obj z → ∃ y, F.obj y = t
  oldInj : ∀ {x y} {f g : Old x y}, F.arrow f = F.arrow g → f = g
  oldAll : ∀ {x y} (a : Old (F.obj x) (F.obj y)), ∃ f : Old x y, F.arrow f = a
  newInj : ∀ {x y} {p q : Letter x y}, F.symbol p = F.symbol q → p = q
  newAll : ∀ {x y} (a : Letter (F.obj x) (F.obj y)), ∃ p : Letter x y, F.symbol p = a
  back : ∀ {x y t} {p : Letter x y} {b : Old (F.obj y) t} {c : Old (F.obj x) t},
    gate (F.symbol p) b c → ∃ (z : X) (a : Old y z) (d : Old x z), gate p a d

namespace Exact
variable {F} (k : F.Exact)
include k

theorem rawInj {a b : Word x y} (h : F.raw a = F.raw b) : a = b := by
  induction a with
  | last f =>
    cases b with
    | last g => rw [k.oldInj (last.inj h)]
    | more => contradiction
  | more p w ih =>
    cases b with
    | last => contradiction
    | more q v =>
      obtain ⟨e,hp,hw⟩ := more.inj h
      cases k.inject e
      cases k.newInj (eq_of_heq hp)
      rw [ih (eq_of_heq hw)]

variable [LetterRules Y]

theorem rawAll (w : Word (F.obj x) (F.obj y)) :
    ∃ v : Word x y, F.raw v = w := by
  suffices ∀ n, ∀ {x y} (w : Word (F.obj x) (F.obj y)), len w < n →
      ∃ v : Word x y, F.raw v = w by
    exact this _ w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro x y w wh
    cases w with
    | last f =>
      obtain ⟨a,rfl⟩ := k.oldAll f
      exact ⟨last a,rfl⟩
    | more p w =>
      obtain ⟨t,rfl⟩ := k.cover (LetterRules.newLe p) (steps w)
      obtain ⟨q,rfl⟩ := k.newAll p
      obtain ⟨v,rfl⟩ := ih w (Nat.lt_of_succ_lt_succ wh)
      exact ⟨more q v,rfl⟩

variable [Laws Y]

theorem backRed {p : Letter x y} {w : Word y z}
    (h : ∃ r, Red (F.symbol p) (F.raw w) r) : ∃ r, Red p w r := by
  obtain ⟨_,t,b,c,v,g,e,_⟩ := h
  obtain ⟨s,a,d,l⟩ := k.back g
  obtain ⟨st,eb,_⟩ := gateUnique (F.survives l) g
  subst t
  cases eq_of_heq eb
  obtain ⟨u,rfl⟩ := k.rawAll v
  exact ⟨_,s,a,d,u,l,k.rawInj (e.trans (F.rawPre a u).symm),rfl⟩

theorem onNormal {w : Word x y} [Laws X] (h : Normal w) : F.map w = F.raw w := by
  induction w with
  | last => rfl
  | more p w ih =>
    obtain ⟨a,b⟩ := (moreNormal p).mp h
    rw [map,ih a,putNo (fun t => b (k.backRed t))]
    rfl

variable [Laws X]

theorem length {w : Word x y} (h : Normal w) : len (F.map w) = len w :=
  (congrArg len (k.onNormal h)).trans (F.rawLen w)

theorem faithful {a b : Word x y} (ha : Normal a) (hb : Normal b)
    (e : F.map a = F.map b) : a = b := by
  rw [k.onNormal ha,k.onNormal hb] at e
  exact k.rawInj e

theorem full {w : Word (F.obj x) (F.obj y)} (h : Normal w) :
    ∃ v : Word x y, Normal v ∧ F.map v = w := by
  obtain ⟨v,rfl⟩ := k.rawAll w
  have n : Normal v := by
    induction v with
    | last => exact lastNormal _
    | more p v ih =>
      obtain ⟨a,b⟩ := (moreNormal _).mp h
      apply (moreNormal _).mpr
      refine ⟨ih a,?_⟩
      rintro ⟨_,t,f,c,u,m,rfl,_⟩
      exact b ⟨_,_,_,_,_,F.survives m,F.rawPre _ _,rfl⟩
  exact ⟨v,n,k.onNormal n⟩

end Exact
end Change
end ProbeWords

namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords
open scoped LiftedLetters
attribute [local instance] mode

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e : H}

theorem Shift.exactChange (u : Shift d e) (k : u.val * d = e) : (u.change P).Exact where
  inject := u.inj
  cover := u.interval
  oldInj := u.mapInj (u.stableExact k _)
  oldAll := u.mapOnto (u.stableExact k _)
  newInj := u.sendInj k
  newAll := u.sendOnto k
  back := by
    intro x y t p b c h
    have l : Ended (u.obj y) := by
      have m : LiftedLetters.Gate (u.send p) b c := h
      generalize u.send p = q at m
      cases m
      assumption
    obtain ⟨a,h⟩ := Shift.hasCoeff (p := p) ((u.endsIff k _).mp l)
    exact ⟨_,_,_,h⟩

end LiftedIntervals
#print axioms LiftedIntervals.Shift.exactChange
#print axioms ProbeWords.Change.Exact.faithful
#print axioms ProbeWords.Change.Exact.full
