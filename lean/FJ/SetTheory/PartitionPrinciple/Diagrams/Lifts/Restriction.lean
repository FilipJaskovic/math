import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Letters

/-!
Restriction of the one-letter data to a larger root. In particular,
a direct-limit letter can now acquire a boundary. Its coefficient is
well defined from the terminal equations F_ij A_j = A_i.
-/
namespace LiftedLetters
open LiftedProbe (Order)
open Base Geometry
variable {X Y : Type 1} [Order X] [Base X] [Geometry X] [Order Y] [Base Y] [Geometry Y]
variable {a x y z : X}

structure OldMap (X Y : Type 1) [Order X] [Base X] [Geometry X]
    [Order Y] [Base Y] [Geometry Y] where
  obj : X → Y
  arr : ∀ {x y}, O x y → O (obj x) (obj y)
  units : ∀ x, arr (idO x) = idO (obj x)
  compose : ∀ {x y z} (f : O x y) (g : O y z), arr (mul f g) = mul (arr f) (arr g)
  bands : ∀ {x y}, band x y → band (obj x) (obj y)
  ends : ∀ {y}, shut y → shut (obj y)
  tip : ∀ {y}, shut y → obj (boundary y) = boundary (obj y)
  bridges : ∀ {y} (h : shut y), HEq (arr (bridge h)) (bridge (ends h))

namespace OldMap
variable (f : OldMap X Y)

private theorem atEnd {u v t : Y} (s : band u v) (h : shut v)
    (b : O v t) (c : O u t) (e : t = boundary v) (k : HEq b (bridge h)) :
    ∃ p, Gate p b c := by
  cases e
  cases eq_of_heq k
  exact ⟨_,Gate.cross s h c⟩

theorem gateImage (s : band x y) (h : shut y) (c : O x (boundary y)) :
    ∃ p, Gate p (f.arr (bridge h)) (f.arr c) :=
  atEnd (f.bands s) (f.ends h) _ _ (f.tip h) (f.bridges h)

/-- The two possible destinations of the open generators over z. For
a still open letter, 'link' is the identity on the translated cut.
For a closing one, 'terminal' is the translated lift of A_i. -/
inductive Route (z : X) where
  | keep
    (dest : Node z → Node (f.obj z))
    (link : ∀ i, O (f.obj (cut i)) (cut (dest i)))
    (path : ∀ {i j}, follows i j → follows (dest i) (dest j))
    (diagram : ∀ {i j} (h : follows i j),
      mul (link i) (next (path h)) = mul (f.arr (next h)) (link j))
  | close
    (endsAt : shut (f.obj z))
    (terminal : ∀ i : Node z, O (f.obj (cut i)) (boundary (f.obj z)))
    (diagram : ∀ {i j} (h : follows i j),
      terminal i = mul (f.arr (next h)) (terminal j))

variable {f} (R : f.Route z)

def Route.tail (i : Node z) : Symbol (f.obj (cut i)) (f.obj z) :=
  match R with
  | .keep dest link _ _ => .fresh (ofEntry ⟨dest i,link i⟩)
  | .close h term _ => .closed (f.bands (proper i)) h (term i)

theorem Route.factor {i j : Node z} (u : follows i j) :
    R.tail i = action (f.arr (next u)) (R.tail j) := by
  cases R with
  | keep dest link path diagram =>
    apply congrArg Symbol.fresh
    apply Quotient.sound
    refine ⟨dest j,path u,here _,?_⟩
    change mul (link i) (next (path u)) =
      mul (mul (f.arr (next u)) (link j)) (next (here (dest j)))
    rw [trivial (next (here (dest j))),right,diagram]
  | close h term diagram =>
    simp only [Route.tail,action,diagram u]

def Route.entry (p : Entry x z) : Symbol (f.obj x) (f.obj z) :=
  action (f.arr p.word) (R.tail p.node)

theorem Route.agree {p q : Entry x z} (h : p.meets q) : R.entry p = R.entry q := by
  obtain ⟨i,u,v,e⟩ := h
  unfold entry
  rw [R.factor u,R.factor v,← actAssoc,← actAssoc,← f.compose,← f.compose,e]

def Route.read : OpenLetter x z → Symbol (f.obj x) (f.obj z) :=
  Quotient.lift R.entry (fun _ _ h => R.agree h)

theorem Route.prefix (a : O x y) (v : OpenLetter y z) :
    R.read (premul a v) = action (f.arr a) (R.read v) := by
  induction v using Quotient.inductionOn with
  | _ p =>
    change R.entry (p.prepend a) = action (f.arr a) (R.entry p)
    simp only [Route.entry,Entry.prepend,f.compose,actAssoc]

theorem Route.generator (i : Node z) :
    R.read (ofEntry ⟨i,idO _⟩) = R.tail i := by
  change action (f.arr (idO _)) _ = _
  rw [f.units,actUnit]


variable (f) (routes : ∀ z, f.Route z)

noncomputable def symbol : Symbol x y → Symbol (f.obj x) (f.obj y)
  | .closed s h c => Classical.choose (f.gateImage s h c)
  | .fresh p => (routes y).read p

theorem survives {p : Symbol x y} {b : O y z} {c : O x z} (h : Gate p b c) :
    Gate (f.symbol routes p) (f.arr b) (f.arr c) := by
  cases h with
  | cross s h c => exact Classical.choose_spec (f.gateImage s h c)

theorem actionMap (a : O x y) (p : Symbol y z) :
    f.symbol routes (action a p) = action (f.arr a) (f.symbol routes p) := by
  cases p with
  | fresh v => exact (routes z).prefix a v
  | closed s h c =>
    have h₁ := f.survives routes (Gate.cross (extend a s) h (mul a c))
    have h₂ := gateAct (f.arr a) (f.survives routes (Gate.cross s h c))
    rw [f.compose] at h₁
    exact fromCoeff h₁ h₂

noncomputable def change : ProbeWords.Change X Y where
  obj := f.obj
  arrow := f.arr
  symbol := f.symbol routes
  units := f.units
  compose := f.compose
  action := f.actionMap routes
  survives := f.survives routes

theorem compatible (p : ProbeWords.Word x y) (q : ProbeWords.Word y z) :
    (f.change routes).map (ProbeWords.run p q) =
      ProbeWords.run ((f.change routes).map p) ((f.change routes).map q) :=
  (f.change routes).mapRun p q

end OldMap

/-- An old prefix of the inserted open letter divides the transported
representative at an actual finite level. This is an equivalence even
when two unrelated old words can become equal after transition. -/
theorem stageTest (f : O x y) (p : Entry x z) :
    DivLetter f (Symbol.fresh (ofEntry p)) ↔
      ∃ (i : Node z) (a : follows p.node i), DivOld f (mul p.word (next a)) := by
  constructor
  · intro h
    obtain ⟨r,e,k⟩ := openPrefix h
    obtain ⟨i,a,b,eq⟩ := (show p.meets r from Quotient.exact e)
    exact ⟨i,a,eq.symm ▸ divExtend k (next b)⟩
  · rintro ⟨i,a,g,e⟩
    rw [entryExtended p a]
    let q : Entry y z := ⟨i,g⟩
    exact ⟨Symbol.fresh (ofEntry q),by rw [e]; rfl⟩

/-- Equality on old arrows and open generators is enough to identify
two restriction maps with the same object map. -/
structure Agrees (f g : ProbeWords.Change X Y) : Prop where
  obj : f.obj = g.obj
  arr : ∀ {x y} (a : O x y), HEq (f.arrow a) (g.arrow a)
  node : ∀ {z} (i : Node z),
    HEq (f.symbol (Symbol.fresh (ofEntry ⟨i,idO _⟩)))
      (g.symbol (Symbol.fresh (ofEntry ⟨i,idO _⟩)))

theorem changeUnique {f g : ProbeWords.Change X Y} (h : Agrees f g) : f = g := by
  cases f with
  | mk fo fa fs fu fc fe fh =>
  cases g with
  | mk go ga gs gu gc ge gh =>
  obtain ⟨ob,ar,nd⟩ := h
  change fo = go at ob
  cases ob
  have ea : @fa = @ga := by
    funext i j a
    exact eq_of_heq (ar a)
  cases ea
  have es : @fs = @gs := by
    funext i j a
    change Symbol i j at a
    cases a with
    | closed s h c =>
      exact fromCoeff (fh (Gate.cross s h c)) (gh (Gate.cross s h c))
    | fresh v =>
      induction v using Quotient.inductionOn with
      | _ p =>
        let k := Symbol.fresh (ofEntry (x := cut p.node) ⟨p.node,idO _⟩)
        have e : Symbol.fresh (ofEntry p) = action p.word k := by
          change Symbol.fresh (ofEntry p) =
            Symbol.fresh (ofEntry (Entry.prepend p.word ⟨p.node,idO _⟩))
          simp only [Entry.prepend,right]
        have base : fs k = gs k := eq_of_heq (nd p.node)
        change fs (Symbol.fresh (ofEntry p)) = gs (Symbol.fresh (ofEntry p))
        rw [e]
        exact (fe p.word k).trans ((congrArg (action (fa p.word)) base).trans (ge p.word k).symm)
  cases es
  rfl

end LiftedLetters
#print axioms LiftedLetters.OldMap.compatible
#print axioms LiftedLetters.changeUnique
#print axioms LiftedLetters.stageTest
