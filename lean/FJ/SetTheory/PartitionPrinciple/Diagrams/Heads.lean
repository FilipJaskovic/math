import FJ.SetTheory.PartitionPrinciple.Diagrams.Words

/-!
Local continuation tests at one root. X is the set of cuts of that
root. Comparison of endpoints is the horizontal prefix order.
-/
namespace ProbeWords
open Alphabet Word Laws

variable {X : Type 1} [Alphabet X] {x y z t a d : X}

def DivOld (f : Old x y) (g : Old x z) : Prop := ∃ h, g = comp f h
def DivLetter (f : Old x y) (p : Letter x z) : Prop := ∃ q, p = act f q
def DivWord (f : Old x y) (w : Word x z) : Prop := ∃ v, w = pre f v

theorem DivWord.last_iff {f : Old x y} {g : Old x z} :
    DivWord f (last g) ↔ DivOld f g := by
  constructor
  · rintro ⟨v,h⟩
    cases v with
    | last u => exact ⟨u,last.inj h⟩
    | more => contradiction
  · rintro ⟨u,rfl⟩
    exact ⟨last u,rfl⟩

theorem DivWord.more_iff {f : Old x y} {p : Letter x z} {w : Word z t} :
    DivWord f (more p w) ↔ DivLetter f p := by
  constructor
  · rintro ⟨v,h⟩
    cases v with
    | last => contradiction
    | more q u =>
      obtain ⟨eq,e,_⟩ := more.inj h
      cases eq
      exact ⟨q,eq_of_heq e⟩
  · rintro ⟨q,rfl⟩
    exact ⟨more q w,rfl⟩

variable [Laws X]

theorem DivOld.word {f : Old x y} {g : Old x z} (h : DivOld f g) (w : Word z t) :
    DivWord f (pre g w) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,preComp f u w⟩

theorem DivWord.normal {f : Old x y} {w : Word x z} (h : DivWord f w) (n : Normal w) :
    ∃ v : Word y z, Normal v ∧ w = pre f v := by
  obtain ⟨v,rfl⟩ := h
  unfold Normal at n
  rw [runPre] at n
  exact ⟨v,preInj n,rfl⟩

/-- These are tests on single symbols and the old system. In particular
the common bound of two prefixes needs only be an old prefix of the
same letter. No common-continuation hypothesis on paths is assumed. -/
class LetterRules (X : Type 1) [Alphabet X] [LE X] : Prop where
  oldLe : ∀ {x y : X}, Old x y → x ≤ y
  newLe : ∀ {x y : X}, Letter x y → x ≤ y
  step : ∀ {x y z : X}, x ≤ y → y ≤ z → x ≤ z
  oldComparable : ∀ {x y z t : X} {f : Old x y} {g : Old x z} {u : Old x t},
    y ≤ z → DivOld f u → DivOld g u → DivOld f g
  oldParallel : ∀ {x y z : X} {f g : Old x y} {u : Old x z},
    DivOld f u → DivOld g u → f = g
  commonPrefix : ∀ {x y z t : X} {f : Old x y} {g : Old x z} {p : Letter x t},
    DivLetter f p → DivLetter g p →
    ∃ (d : X) (u : Old x d), DivOld f u ∧ DivOld g u ∧ DivLetter u p
  closedPrefix : ∀ {x y z t : X} {f : Old x y} {p : Letter x z}
    {b : Old z t} {c : Old x t}, gate p b c → y ≤ z → DivOld f c → DivLetter f p
  strict : ∀ {x y z : X} {p : Letter x y} {b : Old y z} {c : Old x z},
    gate p b c → ¬ z ≤ y
  sameCut : ∀ {x y z t : X} {p q : Letter x y} {b : Old y z} {c : Old x z}
    {b' : Old y t} {c' : Old x t}, gate p b c → gate q b' c' → z = t
  fromCoeff : ∀ {x y z : X} {p q : Letter x y} {b b' : Old y z} {c : Old x z},
    gate p b c → gate q b' c → p = q

variable [LE X] [LetterRules X]
open LetterRules

theorem commonOld {f : Old x y} {g : Old x z} {w : Word x t}
    (h : DivWord f w) (k : DivWord g w) :
    ∃ (d : X) (u : Old x d), DivOld f u ∧ DivOld g u ∧ DivWord u w := by
  cases w with
  | last u =>
    exact ⟨_,u,DivWord.last_iff.mp h,DivWord.last_iff.mp k,
      DivWord.last_iff.mpr ⟨_,(compUnit u).symm⟩⟩
  | more p w =>
    obtain ⟨d,u,hf,hg,hp⟩ := commonPrefix (DivWord.more_iff.mp h) (DivWord.more_iff.mp k)
    exact ⟨d,u,hf,hg,DivWord.more_iff.mpr hp⟩

theorem comparableOld {f : Old x y} {g : Old x z} {w : Word x t}
    (e : y ≤ z) (h : DivWord f w) (k : DivWord g w) : DivOld f g := by
  obtain ⟨_, _, hf, hg, _⟩ := commonOld h k
  exact oldComparable e hf hg

theorem parallelOld {f g : Old x y} {w : Word x t}
    (h : DivWord f w) (k : DivWord g w) : f = g := by
  obtain ⟨_, _, hf, hg, _⟩ := commonOld h k
  exact oldParallel hf hg


omit [LE X] [LetterRules X] in
theorem putCases (p : Letter x y) (u : Word y z) :
    put p u = more p u ∨ Red p u (put p u) := by
  by_cases h : ∃ r, Red p u r
  · obtain ⟨r,k⟩ := h
    right
    rw [putRed k]
    exact k
  exact Or.inl (putNo h)

omit [Laws X] in
theorem gateApart {p q : Letter x y} {b : Old y z} {c : Old x z}
    (k : gate p b c) (u : Word z t) (v : Word y t) : pre c u ≠ more q v := by
  intro h
  obtain ⟨r,_⟩ := (DivWord.more_iff (f := c) (w := v) (p := q)).mp ⟨_,h.symm⟩
  exact strict k (newLe r)

theorem parallelLetter {p q : Letter x y} {u v : Word y t}
    (h : put p u = put q v) : p = q := by
  rcases putCases p u with k | ⟨a,b,c,w,hg,_,k⟩
  · rw [k] at h
    rcases putCases q v with r | ⟨_,b,c,w,hg,_,r⟩
    · rw [r] at h
      exact eq_of_heq (more.inj h).2.1
    · exact False.elim (gateApart hg w u (r.symm.trans h.symm))
  · rw [k] at h
    rcases putCases q v with r | ⟨a',b',c',w',hg',_,r⟩
    · exact False.elim (gateApart hg w v (h.trans r))
    · cases sameCut hg hg'
      have e : c = c' := parallelOld (w := pre c w) ⟨_,rfl⟩ ⟨_,h.trans r⟩
      cases e
      exact fromCoeff hg hg'

theorem oldVsLetter {f : Old x y} {p : Letter x z} {u : Word z t}
    (e : y ≤ z) (h : DivWord f (put p u)) : DivLetter f p := by
  rcases putCases p u with k | ⟨a,b,c,w,hg,_,k⟩
  · rw [k] at h
    exact DivWord.more_iff.mp h
  exact closedPrefix hg e (comparableOld (step e (oldLe b)) h ⟨_,k⟩)

theorem forcedByOld {p : Letter x y} {f : Old x z} {u : Word y t}
    (e : ¬z ≤ y) (h : DivWord f (put p u)) : Red p u (put p u) := by
  rcases putCases p u with k | k
  · rw [k] at h
    obtain ⟨q,_⟩ := DivWord.more_iff.mp h
    exact False.elim (e (newLe q))
  exact k

theorem forcedByLetter {p : Letter x y} {q : Letter x z} {u : Word y t} {v : Word z t}
    (e : ¬z ≤ y) (h : put p u = put q v) : Red p u (put p u) := by
  rcases putCases p u with k | k
  · rw [k] at h
    rcases putCases q v with r | ⟨a,b,c,w,_,_,r⟩
    · rw [r] at h
      obtain ⟨he,_,_⟩ := more.inj h
      cases he
      exact False.elim (e (oldLe (unit _)))
    · obtain ⟨d,_⟩ := (DivWord.more_iff (f := c) (p := p) (w := u)).mp ⟨_,h.trans r⟩
      exact False.elim (e (step (oldLe b) (newLe d)))
  exact k

omit [LE X] [LetterRules X] in
theorem exitAt {p : Letter x y} {b : Old y z} {c : Old x z} {v : Word y t}
    (h : gate p b c) (k : Red p v (put p v)) :
    ∃ w, v = pre b w ∧ put p v = pre c w := by
  obtain ⟨a,b',c',w,hg,hv,hw⟩ := k
  obtain ⟨e,hb,hc⟩ := gateUnique h hg
  cases e
  cases eq_of_heq hb
  cases eq_of_heq hc
  exact ⟨_,hv,hw⟩


omit [LE X] [LetterRules X] in
theorem oldTarget {p : Letter x y} {u : Word y t} {f : Old x t}
    (h : put p u = last f) : Red p u (put p u) := by
  rcases putCases p u with k | k
  · rw [k] at h
    contradiction
  exact k

omit [LE X] [LetterRules X] in
theorem otherTarget {p : Letter x y} {u : Word y t} {q : Letter x z} {v : Word z t}
    (e : y ≠ z) (h : put p u = more q v) : Red p u (put p u) := by
  rcases putCases p u with k | k
  · rw [k] at h
    exact False.elim (e (more.inj h).1)
  exact k

end ProbeWords

#print axioms ProbeWords.commonOld
#print axioms ProbeWords.parallelLetter
#print axioms ProbeWords.oldVsLetter
#print axioms ProbeWords.forcedByLetter
#print axioms ProbeWords.forcedByOld
#print axioms ProbeWords.exitAt
