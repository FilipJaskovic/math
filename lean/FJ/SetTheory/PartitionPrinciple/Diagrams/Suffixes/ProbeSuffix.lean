import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Suffixes

/-! Selected and omitted probes. A selected submonoid can be read
directly on the irreducible word. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

namespace Probe
open Element (original originalLE)
variable [Joins T] {A : Path T} {C D : Part T} {x y : T} {s : A.Letter} {u v : A.Carrier}

def embed (A : Path T) : Inclusion T A.Carrier where
  emb := {
    run := A.ofOld
    cmp := DiagramStage.compare _
    refine := by
      intro x y w h k
      obtain ⟨_,⟨u,rfl⟩,a,b,c⟩ :=
        someOld (DiagramStage.inBase A x) (DiagramStage.inBase A y) h k
      exact ⟨u,originalLE.mp a,originalLE.mp b,c⟩ }
  unit := rfl
  product _ _ := rfl

def generator (A : Path T) (z : A.Carrier) := ∃ i, z = A.u i
abbrev added (A : Path T) (C : Part T) := C.add A.ofOld (generator A)

structure Parameters (A : Path T) (C : Part T) : Prop where
  boundary : C.mem A.b
  stop : C.mem A.e
  along : ∀ {i j : Nat} (p : i ≤ j), C.mem (A.along p)
  last : ∀ i, C.mem (A.finish i)

def selectedLetter (A : Path T) (C : Part T) (s : A.Letter) :=
  ∃ i x, C.mem x ∧ s = A.atStage i x

omit [Joins T] in
theorem shift (k : C.mem x) (m : selectedLetter A C s) :
    selectedLetter A C (A.prepend x s) := by
  obtain ⟨i,y,h,rfl⟩ := m
  exact ⟨i,_,C.mul k h,rfl⟩

omit [Joins T] in
theorem unshift (k : Pair C D) (c : Parameters A C)
    (d : D.mem x) (m : selectedLetter A C (A.prepend x s)) : selectedLetter A C s := by
  induction s using Quotient.inductionOn with
  | _ p =>
    obtain ⟨i,y,h,e⟩ := m
    change A.atStage p.1 (x*p.2) = A.atStage i y at e
    obtain ⟨j,u,v,t⟩ := A.atEq.mp e
    rw [assoc] at t
    exact ⟨j,_,k.right d (t.symm ▸ C.mul h (c.along v)), A.later p.2 u⟩

inductive Clean (A : Path T) (C : Part T) : A.Carrier → Prop
  | old {x : T} : C.mem x → Clean A C (A.ofOld x)
  | term {s : A.Letter} {v : A.Carrier} : selectedLetter A C s →
    ¬A.ofOld A.b ≤ v → Clean A C v → Clean A C (Element.symbol T s * v)

theorem new (s : A.Letter) : Step.symbol (Element.symbol T s) := ⟨s,rfl⟩

theorem existsForm (v : A.Carrier) :
    (∃ x, v = A.ofOld x) ∨ ∃ s : A.Letter, ∃ w,
    ¬A.ofOld A.b ≤ w ∧ v = Element.symbol T s*w ∧ Step.length w < Step.length v := by
  rcases Step.cases v with h|⟨_,w,⟨p,rfl⟩,e,g,l⟩
  · exact Or.inl h
  exact Or.inr ⟨p,w,e,g,l⟩

theorem readOld (h : Clean A C (A.ofOld x)) : C.mem x := by
  generalize e : A.ofOld x = u at h
  cases h with
  | old k => exact (Element.origInject e).symm ▸ k
  | term _ n _ => exact False.elim (Step.fresh (new _) n (e ▸ DiagramStage.inBase A x))

theorem readNew (n : ¬A.ofOld A.b ≤ v)
    (h : Clean A C (Element.symbol T s * v)) : selectedLetter A C s ∧ Clean A C v := by
  generalize e : Element.symbol T s * v = u at h
  cases h with
  | old _ => exact False.elim (Step.fresh (new s) n ⟨_,e⟩)
  | term h k t =>
    have b := Step.retain (new s) (new _) n k e
    have r := Element.symInject b
    subst s
    exact ⟨h,(cancel e).symm ▸ t⟩


theorem oldLeft (k : Pair C D) (c : Parameters A C) (d : D.mem x)
    (h : Clean A C (A.ofOld x*u)) : Clean A C u := by
  rcases existsForm u with ⟨y,rfl⟩|⟨s,v,n,rfl,_⟩
  · exact .old (k.right d (readOld (x:=x*y) h))
  rw [←assoc] at h
  change Clean A C (Element.symbol T (A.prepend x s)*v) at h
  obtain ⟨l,m⟩ := readNew n h
  exact .term (unshift k c d l) n m

omit [Joins T] in
theorem oldPush (d : C.mem x) (h : Clean A C u) : Clean A C (A.ofOld x*u) := by
  cases h with
  | old t => exact .old (C.mul d t)
  | term s n v =>
    rw [←assoc]
    exact .term (shift d s) n v

omit [Joins T] in
theorem cross (A : Path T) (i : Nat) : A.u i * A.ofOld A.b = A.ofOld (A.finish i*A.e) := by
  have t := Element.crossing (T:=T) (A.atStage i 1)
  change A.u i * A.ofOld A.b = A.ofOld (1 * A.finish i * A.e) at t
  rwa [oneMul] at t

theorem generatorLeft (k : Pair C D) (c : Parameters A C) (i : Nat)
    (h : Clean A C (A.u i*v)) : Clean A C v := by
  by_cases l : A.ofOld A.b ≤ v
  · obtain ⟨t,rfl⟩ := leIff.mp l
    rw [←assoc,cross] at h
    exact oldPush c.boundary (oldLeft k c (k.incl (C.mul (c.last i) c.stop)) h)
  exact (readNew (s:=A.atStage i 1) l h).2

theorem generatorPush (k : Pair C D) (c : Parameters A C) (i : Nat)
    (h : Clean A C v) : Clean A C (A.u i*v) := by
  by_cases l : A.ofOld A.b ≤ v
  · obtain ⟨t,rfl⟩ := leIff.mp l
    rw [←assoc,cross]
    exact oldPush (C.mul (c.last i) c.stop) (oldLeft k c (k.incl c.boundary) h)
  exact .term ⟨i,1,C.unit,rfl⟩ l h


omit [Joins T] in
theorem symbolOf (A : Path T) (i : Nat) (x : T) :
    Element.symbol T (A.atStage i x) = A.ofOld x * A.u i := by
  change Element.symbol T (A.atStage i x) = Element.symbol T (A.atStage i (x*1))
  rw [mulOne]

theorem iffClean (k : Pair C D) (c : Parameters A C) :
    (added A C).mem u ↔ Clean A C u := by
  constructor
  · intro h
    suffices ∀ v, Clean A C v → Clean A C (u*v) by
      simpa only [mulOne] using this 1 (.old C.unit)
    change Part.Words _ _ at h
    induction h with
    | one => intro v; rw [oneMul]; exact id
    | letter h =>
      intro v f
      rcases h with ⟨x,d,rfl⟩|⟨i,rfl⟩
      · exact oldPush d f
      exact generatorPush k c i f
    | product _ _ a b =>
      intro v f
      rw [assoc]
      exact a _ (b _ f)
  intro h
  induction h with
  | old d => exact Part.old d
  | term l _ _ t =>
    obtain ⟨i,x,d,rfl⟩ := l
    rw [symbolOf]
    exact (added A C).mul ((added A C).mul (Part.old d) (Part.new ⟨i,rfl⟩)) t

theorem selected (k : Pair C D) (c : Parameters A C) :
    Pair (added A C) (added A D) := by
  refine ⟨Part.monotone k _ _,Part.left ?_⟩
  rintro _ y (⟨x,d,rfl⟩|⟨i,rfl⟩) h
  · exact (iffClean k c).mpr (oldLeft k c d ((iffClean k c).mp h))
  exact (iffClean k c).mpr (generatorLeft k c i ((iffClean k c).mp h))


theorem atBirth (A : Path T) :
    Pair ((embed A).send (Part.total T)) (Part.total A.Carrier) := by
  refine ⟨fun _ => trivial,?_⟩
  rintro x y _ ⟨z,_,k⟩
  rcases existsForm x with ⟨w,rfl⟩|⟨s,v,n,rfl,_⟩
  · obtain ⟨a,_,rfl⟩ := (embed A).suffix (x:=w) k
    exact ⟨a,trivial,rfl⟩
  have zl := DiagramStage.inBase A z
  have h : Element.symbol T s*v ≤ A.ofOld z := leIff.mpr ⟨y,k.symm⟩
  have l : ¬Keeps (Element.symbol T s) (A.ofOld z) := fun q => q.notOld (new s) zl
  obtain ⟨g,e⟩ := exits (new s) ⟨v,n,rfl⟩ h l
  obtain ⟨d,od,f⟩ := Step.quotient e.old zl (e.first h l)
  obtain ⟨c,oc,t⟩ := e.mul
  have r : y = c*d := cancel (k.trans (f.trans (by rw [t,assoc])))
  obtain ⟨a,p⟩ := Step.multiply oc od
  exact ⟨a,trivial,r.trans p⟩

theorem all (A : Path T) (u : A.Carrier) : (added A (Part.total T)).mem u := by
  suffices ∀ n, ∀ v : A.Carrier, Step.length v < n → (added A (Part.total T)).mem v by
    exact this _ u (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro v h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro v h
    rcases existsForm v with ⟨x,rfl⟩|⟨s,w,_,rfl,l⟩
    · exact Part.old (C:=Part.total T) (x:=x) trivial
    refine (added A (Part.total T)).mul ?_ (ih _ (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ h)))
    induction s using Quotient.inductionOn with
    | _ p =>
      change (added A (Part.total T)).mem (Element.symbol T (A.atStage p.1 p.2))
      rw [symbolOf]
      exact (added A (Part.total T)).mul (Part.old trivial) (Part.new ⟨p.1,rfl⟩)

end Probe
end
end HorizontalSuffix

#print axioms HorizontalSuffix.Probe.selected
#print axioms HorizontalSuffix.Probe.atBirth
#print axioms HorizontalSuffix.Probe.all
