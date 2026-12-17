import FJ.SetTheory.PartitionPrinciple.Models.Consequences.OrdinalLabels

/-! The ordinal-code corollary of §4. The graph of any relation between ordinals is read from
one ground name for the binary forcing. Only the rows of a single
support are needed. No diagram filter occurs in the evaluation of the
code on the retained digits. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open DiagramForcing
open CountableGround Event SymmetricTree Tree Event.Stage
open Material Material.Cardinals
open Material.Language (pair pair_eq)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

namespace Setup.Suborder.Frame.Old
variable {S : Setup μ N} {R : Frame S} {e : State R.D R.I} {p : R.D}
variable {A : Type 1} {x : R.Point}

abbrev RowCode (R : Frame S) (p : R.D) (A : Type 1) :=
  A → A → Bits (Subtype (R.ground.has p)) ArraySize.K → Prop

def record (p : R.D) (x : R.Point) (A : Type 1) : RowCode R p A :=
  fun i j => Ground.onRows p (valueAt x i j)

def accepts (R : Frame S) (F : R.I → ArraySize.K → Bool) (p : R.D)
    (c : RowCode R p A) (i j : A) :=
  ∃ d, c i j d ∧ Bits.Read (fun k => F k.val) d

private theorem atSupport (k : fixes p x) (a : (Event.down e.d).seen p) (i j : A) :
    SymmetricTree.Basis.reads (R.run.filter e) (valueAt x i j) ↔
      accepts R e.F p (record p x A) i j := by
  refine Iff.trans ?_ (Ground.visibleOnRows (F:=e.F) (fixedAt k i j) p Order.rfl)
  constructor
  · rintro ⟨m,⟨v,b⟩,l⟩
    obtain ⟨t,_,o,u⟩ := (Event.down e.d).common _ _ a b
    have w : Ground.Sees e.F m.dia (valueAt x i j) := ⟨m,rfl,v,l⟩
    exact (w.up u).down o (fixedAt k i j)
  rintro ⟨m,rfl,v,l⟩
  exact ⟨m,⟨v,a⟩,l⟩

private theorem codeSupport (x : R.Point) (u : R.names.old x) (A : Type 1) :
    Possible (fun e : State R.D R.I => ∃ p : R.D, has e p ∧ has e (record p x A) ∧
      (Event.down e.d).seen p ∧ fixes p x) := by
  have d : Event.dense (fun m : R.P => fixes m.dia x) := by
    intro m
    obtain ⟨n,b,_,v⟩ := fullSupport u m
    exact ⟨_,b,v⟩
  apply ((R.run.meet _ d).and (Possible.each fun m : R.P =>
    (Possible.haveAt m.dia).and (Possible.haveAt (record m.dia x A)))).map
  rintro e ⟨⟨m,l,b,v⟩,t⟩
  exact ⟨_,(t m l).1,(t m l).2,b.2,v⟩

/-- A single binary name for all pairs from a retained ground alphabet. -/
theorem tables (R : Frame S) (A : Type 1) :
    Possible (fun e => ∀ h : Good R e, ∀ z : R.V e,
      ∃ (p : R.D) (c : RowCode R p A), has e p ∧ has e c ∧
        ∀ i : A, has e i → ∀ j : A, has e j →
          (edge z (h.read.num i) (h.read.num j) ↔ accepts R e.F p c i j)) := by
  apply ((liftName fun x u => codeSupport (R:=R) x u A).and (listTest R.C A)).map
  intro e k h z
  obtain ⟨x,u,rfl⟩ := h.read.total z
  obtain ⟨p,b,t,q,f⟩ := k.1 x u
  refine ⟨p,_,b,t,?_⟩
  intro i l j d
  exact (readAt h k.2 k.2 u l d).symm.trans (atSupport f q i j)

def OrdinalGraph {V : Type 2} [Language V] (z : V) :=
  ∀ w, w ∈ z → ∃ a b, IsOrdinal a ∧ IsOrdinal b ∧ w = Material.Language.pair a b

def Coded (h : Good R e) (z : R.V e) :=
  ∃ (A : Type 1) (p : R.D) (c : RowCode R p A), has₁ e A ∧ has e p ∧ has e c ∧
    ∀ w, w ∈ z ↔ ∃ i j : A, has e i ∧ has e j ∧
      w = pair (h.read.num i) (h.read.num j) ∧ accepts R e.F p c i j

omit [ArraySize] in
private theorem endpoints {V : Type 2} [Language V] [Material.Pairing V] {a b z : V}
    (g : edge z a b) : Occurs a z ∧ Occurs b z := by
  have v : Material.Pairing.two a b ∈ pair a b := by
    rw [Material.Pairing.eq]
    exact Material.Pairing.mem.mpr (.inr rfl)
  exact ⟨.step g (.step v (.step (Material.Pairing.mem.mpr (.inl rfl)) .self)),
    .step g (.step v (.step (Material.Pairing.mem.mpr (.inr rfl)) .self))⟩

/-- This includes every ordinal-indexed sequence of ordinals, with no
prescribed bound on its domain or its values. -/
theorem ordinalCodes (R : Frame S) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Material.Pairing (R.V e)],
      ∀ z : R.V e, OrdinalGraph z → Coded h z) := by
  apply ((ordinalLabels R).and (Possible.each₁ (tables R))).map
  rintro e ⟨labels,table⟩ h _ _ z g
  obtain ⟨A,v,k⟩ := labels h z
  obtain ⟨p,c,d,f,t⟩ := table A v h z
  refine ⟨_,_,_,v,d,f,?_⟩
  intro w
  constructor
  · intro m
    obtain ⟨a,b,r,s,rfl⟩ := g w m
    have l := endpoints (show edge z a b from m)
    obtain ⟨i,o,rfl⟩ := k a l.1 r
    obtain ⟨j,y,rfl⟩ := k b l.2 s
    exact ⟨i,j,o,y,rfl,(t i o j y).mp m⟩
  rintro ⟨i,j,o,y,rfl,b⟩
  exact (t i o j y).mpr b

/-- For a sequence on the von Neumann naturals we can dispense with
the binary generic as well. The function f itself is retained. -/
def GroundStream (h : Good R e) (z : R.V e) :=
  ∃ (A : Type 1) (f : GroundOmega → A), has₁ e A ∧ has e f ∧
    ∀ n : Nat, has e (f ⟨n⟩) ∧ edge z (Stream.numeral h n) (h.read.num (f ⟨n⟩))

private theorem oldStream (h : Good R e) [Sets (R.V e)] [Base (R.V e)]
    [Material.Pairing (R.V e)] (s : Stream.Standard R e) (v : Streams R A e)
    (t : has₁ e A) (z : R.V e) (k : AlphabetFor h z A)
    (g : Maps (el (Stream.naturals h)) IsOrdinal z) : GroundStream h z := by
  let enum := h.read.see (Stream.enumeration R)
  let Q (x y : R.V e) := ∃ n, edge enum n x ∧ edge z n y
  have d : Defined₂ Q := fun i j => .ex (.and
    (.edge (.param enum) .last i.prev) (.edge (.param z) .last j.prev))
  have query (x y) : Q x y ↔
      ∃ n, x = h.read.num (ULift.up.{1} n) ∧ edge z (Stream.numeral h n) y := by
    constructor
    · rintro ⟨n,r,w⟩
      obtain ⟨l,p⟩ := (s.enumMem h _).mp r
      obtain ⟨rfl,e⟩ := pair_eq p
      exact ⟨l,e,w⟩
    exact fun ⟨l,e,w⟩ => ⟨_,(s.enumMem h _).mpr ⟨l,by rw [e]⟩,w⟩
  have bounds (x y) (a : Q x y) : x ∈ Stream.domain h ∧ y ∈ carrier h A := by
    obtain ⟨n,rfl,b⟩ := (query ..).mp a
    exact ⟨(s.mem_domain h _).mpr ⟨_,rfl⟩,
      (h.read.hasNumber v.letters _).mpr (k _ (endpoints b).2 (g.dst b))⟩
  obtain ⟨r,c,o⟩ := Material.graph _ _ d bounds
  have w : r ∈ functions (Stream.domain h) (carrier h A) := by
    refine mem_functions.mpr ⟨c,⟨?_,fun _ _ b => (bounds _ _ ((o ..).mp b)).2,?_⟩⟩
    · intro x
      constructor
      · intro a
        obtain ⟨⟨n⟩,rfl⟩ := (s.mem_domain h _).mp a
        obtain ⟨y,b⟩ := g.apply ((s.numberMem h _).mpr ⟨n,rfl⟩)
        exact ⟨y,(o ..).mpr ((query ..).mpr ⟨n,rfl,b⟩)⟩
      exact fun ⟨_,b⟩ => (bounds _ _ ((o ..).mp b)).1
    intro x y y' b b'
    obtain ⟨n,rfl,j⟩ := (query ..).mp ((o ..).mp b)
    obtain ⟨m,i,l⟩ := (query ..).mp ((o ..).mp b')
    have q : n = m := congrArg ULift.down
      (h.read.num_inj s.nums.toDigits (s.keep _) (s.keep _) i)
    subst m
    exact g.val j l
  obtain ⟨f,l,j⟩ := v.represented h w
  refine ⟨A,f,t,l,?_⟩
  intro n
  obtain ⟨m,i,b⟩ := (query ..).mp ((o ..).mp (j ⟨n⟩))
  have q : n = m := congrArg ULift.down
    (h.read.num_inj s.nums.toDigits (s.keep _) (s.keep _) i)
  subst m
  exact ⟨v.entries _ l _,b⟩

theorem ordinalStreams (R : Frame S) :
    Possible (fun e => ∀ h : Good R e, ∀ [Sets (R.V e)] [Base (R.V e)] [Material.Pairing (R.V e)],
      ∀ z : R.V e, Maps (el (Stream.naturals h)) IsOrdinal z → GroundStream h z) := by
  apply ((ordinalLabels R).and ((Stream.standard R).and (Possible.each₁ (streams R)))).map
  rintro e ⟨labels,s,v⟩ h _ _ _ z g
  obtain ⟨A,t,k⟩ := labels h z
  exact oldStream h s (v A t) t z k g

#print axioms ordinalCodes
#print axioms ordinalStreams

end Setup.Suborder.Frame.Old
end
end DiagramStage.Construction
