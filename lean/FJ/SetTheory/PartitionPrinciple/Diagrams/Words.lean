import Std

/-!
Left actions of old arrows and new letters on paths at a fixed root.
The calculation is independent of the choice of the horizontal monoid.
-/
namespace ProbeWords

class Alphabet (X : Type 1) where
  Old : X → X → Type 1
  Letter : X → X → Type 1
  unit (x : X) : Old x x
  comp {x y z : X} : Old x y → Old y z → Old x z
  act {x y z : X} : Old x y → Letter y z → Letter x z
  gate {x y z : X} : Letter x y → Old y z → Old x z → Prop

open Alphabet
variable {X : Type 1} [Alphabet X]

/-- The local conditions on the single-letter data, before introducing paths. -/
class Laws (X : Type 1) [Alphabet X] : Prop where
  unitComp : ∀ {x y : X} (f : Old x y), comp (unit x) f = f
  compUnit : ∀ {x y : X} (f : Old x y), comp f (unit y) = f
  compAssoc : ∀ {a x y z : X} (f : Old a x) (g : Old x y) (h : Old y z),
    comp (comp f g) h = comp f (comp g h)
  unitAct : ∀ {x y : X} (p : Letter x y), act (unit x) p = p
  compAct : ∀ {a x y z : X} (f : Old a x) (g : Old x y) (p : Letter y z),
    act (comp f g) p = act f (act g p)
  compCancel : ∀ {x y z : X} {f : Old x y} {g h : Old y z},
    comp f g = comp f h → g = h
  actCancel : ∀ {x y z : X} {f : Old x y} {p q : Letter y z},
    act f p = act f q → p = q
  gateUnique : ∀ {x y z t : X} {p : Letter x y} {b : Old y z} {c : Old x z}
    {b' : Old y t} {c' : Old x t}, gate p b c → gate p b' c' →
      z = t ∧ HEq b b' ∧ HEq c c'
  gateAct : ∀ {a x y z : X} (f : Old a x) {p : Letter x y} {b : Old y z} {c : Old x z},
    gate p b c → gate (act f p) b (comp f c)
  gateBack : ∀ {a x y z : X} {f : Old a x} {p : Letter x y} {b : Old y z} {c : Old a z},
    gate (act f p) b c → ∃ d, gate p b d ∧ c = comp f d
  separation : ∀ {x y z : X} {p : Letter x y} {b : Old y z} {c : Old x z},
    gate p b c → ∀ q : Letter z y, act c q ≠ p
  proper : ∀ {x y z : X} {p : Letter x y} {b : Old y z} {c : Old x z},
    gate p b c → ∀ u : Old z y, comp b u ≠ unit y

inductive Word : X → X → Type 1 where
  | last {x y : X} (f : Old x y) : Word x y
  | more {x y z : X} (p : Letter x y) (w : Word y z) : Word x z

open Word Laws
variable {a x y z t : X}

def len : {x : X} → Word x y → Nat
  | _, last _ => 0
  | _, more _ w => (len w).succ

def pre (f : Old a x) : Word x y → Word a y
  | last h => last (comp f h)
  | more p w => more (act f p) w

theorem lenPre (f : Old a x) (w : Word x y) : len (pre f w) = len w := by
  cases w <;> rfl

variable [Laws X]

theorem preUnit (w : Word x y) : pre (unit x) w = w := by
  cases w <;> simp [pre, unitComp, unitAct]

theorem preComp (f : Old a x) (g : Old x y) (w : Word y z) :
    pre (comp f g) w = pre f (pre g w) := by
  cases w <;> simp [pre, compAssoc, compAct]

theorem preInj {f : Old a x} {u v : Word x y} (e : pre f u = pre f v) : u = v := by
  cases u with
  | last g =>
    cases v with
    | last h =>
      have eq := compCancel (last.inj e)
      rw [eq]
    | more => contradiction
  | more p w =>
    cases v with
    | last => contradiction
    | more q w' =>
      simp only [pre] at e
      obtain ⟨t, hp, hw⟩ := more.inj e
      cases t
      cases eq_of_heq hw
      cases actCancel (eq_of_heq hp)
      rfl

/-- A single reduction at the new head. -/
def Red (p : Letter x y) (w : Word y z) (r : Word x z) : Prop :=
  ∃ (t : X) (b : Old y t) (c : Old x t) (u : Word t z),
    gate p b c ∧ w = pre b u ∧ r = pre c u

theorem uniqueRed {p : Letter x y} {w : Word y z} {u v : Word x z}
    (hu : Red p w u) (hv : Red p w v) : u = v := by
  obtain ⟨t,b,c,s,h,e,rfl⟩ := hu
  obtain ⟨t',b',c',s',h',e',rfl⟩ := hv
  obtain ⟨eq,hb,hc⟩ := gateUnique h h'
  subst t'
  cases eq_of_heq hb
  cases eq_of_heq hc
  rw [preInj (e.symm.trans e')]

noncomputable def put (p : Letter x y) (w : Word y z) : Word x z := by
  classical
  exact if h : ∃ r, Red p w r then Classical.choose h else more p w

theorem putRed {p : Letter x y} {w : Word y z} {r : Word x z}
    (h : Red p w r) : put p w = r := by
  unfold put
  split
  · rename_i k
    exact uniqueRed (Classical.choose_spec k) h
  · rename_i k
    exact False.elim (k ⟨_,h⟩)

theorem putGate {p : Letter x y} {b : Old y t} {c : Old x t}
    (h : gate p b c) (w : Word t z) : put p (pre b w) = pre c w :=
  putRed ⟨_,_,_,_,h,rfl,rfl⟩

omit [Laws X] in
theorem putNo {p : Letter x y} {w : Word y z} (h : ¬∃ r, Red p w r) :
    put p w = more p w := by
  unfold put
  exact dif_neg h

theorem putPre (f : Old a x) (p : Letter x y) (w : Word y z) :
    put (act f p) w = pre f (put p w) := by
  by_cases h : ∃ r, Red p w r
  · obtain ⟨_, _, b, c, u, hb, rfl, _⟩ := h
    rw [putGate hb, putGate (gateAct f hb), preComp]
  · have h' : ¬∃ r, Red (act f p) w r := by
      rintro ⟨_, _, b, c, u, hb, rfl, _⟩
      obtain ⟨d,hd,_⟩ := gateBack hb
      exact h ⟨pre d u, _, _, _, _, hd, rfl, rfl⟩
    rw [putNo h, putNo h']
    rfl

theorem separated {p : Letter x y} {b : Old y t} {c : Old x t}
    (h : gate p b c) (w : Word t z) (v : Word y z) : pre c w ≠ more p v := by
  cases w with
  | last => intro e; contradiction
  | more q u =>
    intro e
    obtain ⟨et,ep,_⟩ := more.inj e
    cases et
    exact separation h q (eq_of_heq ep)

theorem putInj {p : Letter x y} {u v : Word y z} (e : put p u = put p v) : u = v := by
  by_cases h : ∃ r, Red p u r
  · obtain ⟨_, t, b, c, w, hg, rfl, _⟩ := h
    rw [putGate hg] at e
    by_cases h' : ∃ r, Red p v r
    · obtain ⟨_, t', b', c', w', hg', rfl, _⟩ := h'
      obtain ⟨eq,hb,hc⟩ := gateUnique hg hg'
      subst t'
      cases eq_of_heq hb
      cases eq_of_heq hc
      rw [putGate hg] at e
      rw [preInj e]
    rw [putNo h'] at e
    exact False.elim (separated hg w v e)
  rw [putNo h] at e
  by_cases h' : ∃ r, Red p v r
  · obtain ⟨_, t, b, c, w, hg, rfl, _⟩ := h'
    rw [putGate hg] at e
    exact False.elim (separated hg w u e.symm)
  rw [putNo h'] at e
  exact eq_of_heq (more.inj e).2.2

theorem putUnit (p : Letter x y) : put p (last (unit y)) = more p (last (unit y)) := by
  apply putNo
  rintro ⟨_, t, b, c, w, h, e, _⟩
  cases w with
  | last g => exact proper h g (last.inj e.symm)
  | more => contradiction


noncomputable def run : {x : X} → Word x y → Word y z → Word x z
  | _, last f, v => pre f v
  | _, more p w, v => put p (run w v)

theorem runInj (w : Word x y) {u v : Word y z} (e : run w u = run w v) : u = v := by
  induction w with
  | last => exact preInj e
  | more p w ih => exact ih (putInj e)

theorem runPre (f : Old a x) (w : Word x y) (v : Word y z) :
    run (pre f w) v = pre f (run w v) := by
  cases w with
  | last g => exact preComp f g v
  | more p u => exact putPre f p (run u v)

theorem runPut (p : Letter a x) (w : Word x y) (v : Word y z) :
    run (put p w) v = put p (run w v) := by
  by_cases h : ∃ r, Red p w r
  · obtain ⟨_, _, b, c, u, hb, rfl, _⟩ := h
    rw [putGate hb, runPre, runPre, putGate hb]
  rw [putNo h]
  rfl

theorem runAssoc (w : Word a x) (u : Word x y) (v : Word y z) :
    run (run w u) v = run w (run u v) := by
  induction w with
  | last f => exact runPre f u v
  | more p w ih => rw [run, run, runPut, ih]

def Normal (w : Word x y) : Prop := run w (last (unit y)) = w

theorem lastNormal (f : Old x y) : Normal (last f) := by
  simp [Normal, run, pre, compUnit]

theorem putNormal (p : Letter a x) {u : Word x y} (hu : Normal u) :
    Normal (put p u) := by
  unfold Normal at *
  rw [runPut, hu]

theorem moreNormal (p : Letter a x) {u : Word x y} :
    Normal (more p u) ↔ Normal u ∧ ¬∃ r, Red p u r := by
  constructor
  · intro k
    let v := run u (last (unit y))
    have e : put p v = more p u := k
    by_cases h : ∃ r, Red p v r
    · obtain ⟨_,t,b,c,w,hg,eq,_⟩ := h
      rw [eq, putGate hg] at e
      exact False.elim (separated hg w u e)
    rw [putNo h] at e
    have eq : v = u := eq_of_heq (more.inj e).2.2
    exact ⟨eq, eq ▸ h⟩
  · rintro ⟨hu,h⟩
    rw [← putNo h]
    exact putNormal p hu

theorem runNormal (w : Word a x) {u : Word x y} (hu : Normal u) :
    Normal (run w u) := by
  unfold Normal at *
  rw [runAssoc, hu]

noncomputable def normalize (w : Word x y) := run w (last (unit y))

theorem normalizes (w : Word x y) : Normal (normalize w) :=
  runNormal w (lastNormal _)

theorem sameRun (w : Word x y) (v : Word y z) : run (normalize w) v = run w v := by
  unfold normalize
  rw [runAssoc, run, preUnit]

theorem sameForm {u v : Word x y} :
    normalize u = normalize v ↔ ∀ (z : X) (w : Word y z), run u w = run v w := by
  constructor
  · intro e z w
    rw [← sameRun u w, e, sameRun]
  · intro e
    exact e y (last (unit y))

theorem lenPut (p : Letter a x) (w : Word x y) :
    len (put p w) ≤ (len w).succ := by
  by_cases h : ∃ r, Red p w r
  · obtain ⟨_, _, b, c, u, hb, rfl, _⟩ := h
    rw [putGate hb, lenPre, lenPre]
    exact Nat.le_succ _
  rw [putNo h]
  exact Nat.le_refl _

abbrev Arrow (x y : X) := { w : Word x y // Normal w }

namespace Arrow

noncomputable def id (x : X) : Arrow x x := ⟨_,lastNormal (unit x)⟩
noncomputable def mul (u : Arrow x y) (v : Arrow y z) : Arrow x z :=
  ⟨_,runNormal u.val v.property⟩

theorem assoc (u : Arrow a x) (v : Arrow x y) (w : Arrow y z) :
    mul (mul u v) w = mul u (mul v w) :=
  Subtype.ext (runAssoc _ _ _)

theorem idMul (w : Arrow x y) : mul (id x) w = w :=
  Subtype.ext (preUnit w.val)

theorem mulId (w : Arrow x y) : mul w (id y) = w :=
  Subtype.ext w.property

theorem cancel {w : Arrow a x} {u v : Arrow x y} (e : mul w u = mul w v) : u = v :=
  Subtype.ext (runInj w.val (congrArg Subtype.val e))

end Arrow


/-- Single-letter maps used to restrict to a later root. New reductions
are allowed there, but every existing reduction must still work. -/
structure Change (X Y : Type 1) [Alphabet X] [Alphabet Y] where
  obj : X → Y
  arrow : ∀ {x y : X}, Old x y → Old (obj x) (obj y)
  symbol : ∀ {x y : X}, Letter x y → Letter (obj x) (obj y)
  units : ∀ x, arrow (unit x) = unit (obj x)
  compose : ∀ {x y z : X} (f : Old x y) (g : Old y z),
    arrow (comp f g) = comp (arrow f) (arrow g)
  action : ∀ {x y z : X} (f : Old x y) (p : Letter y z),
    symbol (act f p) = act (arrow f) (symbol p)
  survives : ∀ {x y z : X} {p : Letter x y} {b : Old y z} {c : Old x z},
    gate p b c → gate (symbol p) (arrow b) (arrow c)

namespace Change
variable {Y Z : Type 1} [Alphabet Y] [Alphabet Z] [Laws Y] [Laws Z]

def id (X : Type 1) [Alphabet X] : Change X X where
  obj x := x
  arrow f := f
  symbol p := p
  units _ := rfl
  compose _ _ := rfl
  action _ _ := rfl
  survives h := h

def thenMap (F : Change X Y) (G : Change Y Z) : Change X Z where
  obj x := G.obj (F.obj x)
  arrow f := G.arrow (F.arrow f)
  symbol p := G.symbol (F.symbol p)
  units x := by rw [F.units, G.units]
  compose f g := by rw [F.compose, G.compose]
  action f p := by rw [F.action, G.action]
  survives h := G.survives (F.survives h)

variable (F : Change X Y)

noncomputable def map : {x : X} → Word x y → Word (F.obj x) (F.obj y)
  | _, last f => last (F.arrow f)
  | _, more p u => put (F.symbol p) (map u)

omit [Laws X] in
theorem mapPre (f : Old a x) (w : Word x y) :
    F.map (pre f w) = pre (F.arrow f) (F.map w) := by
  cases w with
  | last h => simp only [pre, map, F.compose]
  | more p u => simp only [pre, map, F.action, putPre]

theorem mapPut (p : Letter a x) (w : Word x y) :
    F.map (put p w) = put (F.symbol p) (F.map w) := by
  by_cases h : ∃ r, Red p w r
  · obtain ⟨_, _, b, c, u, hb, rfl, _⟩ := h
    rw [putGate hb, mapPre, mapPre, putGate (F.survives hb)]
  rw [putNo h]
  rfl

theorem mapRun (u : Word x y) (v : Word y z) :
    F.map (run u v) = run (F.map u) (F.map v) := by
  induction u with
  | last f => exact F.mapPre f v
  | more p w ih => rw [run, mapPut, ih, map, runPut]

omit [Laws X] in
theorem mapNormal (u : Word x y) : Normal (F.map u) := by
  induction u with
  | last f => exact lastNormal _
  | more p w ih => exact putNormal _ ih

omit [Laws X] in
theorem nonincrease (u : Word x y) : len (F.map u) ≤ len u := by
  induction u with
  | last => exact Nat.le_refl _
  | more p w ih => exact Nat.le_trans (lenPut _ _) (Nat.succ_le_succ ih)

omit [Laws X] in
theorem mapTwice (G : Change Y Z) (u : Word x y) :
    G.map (F.map u) = (F.thenMap G).map u := by
  induction u with
  | last => rfl
  | more p w ih => rw [map, mapPut, ih]; rfl

theorem mapId (w : Word x y) : (id X).map w = normalize w := by
  induction w with
  | last f => exact (lastNormal f).symm
  | more p w ih => rw [map, ih]; rfl

end Change
end ProbeWords

#print axioms ProbeWords.Arrow.assoc
#print axioms ProbeWords.Arrow.cancel
#print axioms ProbeWords.Change.mapRun
#print axioms ProbeWords.Change.mapTwice
