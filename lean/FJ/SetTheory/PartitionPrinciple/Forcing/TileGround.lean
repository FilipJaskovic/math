import FJ.SetTheory.PartitionPrinciple.Forcing.Frames

/-! Construction of the ground poset in the support calculation.
Only pair and triple prescriptions are needed. The index supply and the
existence of the required frames in the final diagram system are explicit.
-/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open Point
open Tile (Pairable)
variable {kind : I → Bool}

abbrev FiniteLabel (n : Nat) := ULift.{1} (Fin n)

/-- The only two arities of mergers needed for support descent. -/
def Builds (P T L : Type 1) [Monoid T] [Order P] [Mul P] [System P T] :=
  ∀ A : DiagramStage.Attachment L P T, Nonempty (Frame A)

namespace Tile

def pair (s t : Tile P T I kind) (h : s.Pairable t) : Batch P T Two kind where
  tile b := match b with | .lo => s | .hi => t
  precise := by
    intro i j
    cases i <;> cases j
    · exact .same s
    · exact h
    · exact h.flip
    · exact .same t

def triple (x y z : Tile P T I kind) (a : y.Pairable x) (b : z.Pairable x)
    (c : y.Pairable z) : Batch P T (Option Two) kind where
  tile
    | none => x
    | some .lo => y
    | some .hi => z
  precise := by
    rintro (_|(_|_)) (_|(_|_))
    · exact .same x
    · exact a.flip
    · exact b.flip
    · exact a
    · exact .same y
    · exact c
    · exact b
    · exact c.flip
    · exact .same z

theorem pairCommon (room : Fillable P T kind) (b : Builds P T DiagramForcing.Two)
    {s t : Tile P T I kind} (h : s.Pairable t) : ∃ w, s ≤ w ∧ t ≤ w := by
  obtain ⟨m⟩ := b (pair s t h).prescription
  obtain ⟨w,_,u⟩ := Batch.amalgamate (B := pair s t h) m room
  exact ⟨w,u .lo,u .hi⟩

theorem threeCommon (room : Fillable P T kind) (b : Builds P T (Option DiagramForcing.Two))
    {x y z : Tile P T I kind} (h : y.Pairable x) (k : z.Pairable x)
    (l : y.Pairable z) : ∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w := by
  obtain ⟨m⟩ := b (triple x y z h k l).prescription
  obtain ⟨w,_,u⟩ := Batch.amalgamate (B := triple x y z h k l) m room
  exact ⟨w,u none,u (some .lo),u (some .hi)⟩

end Tile

variable [Group G] [Action G I]
class Colored (G : Type 1) [Group G] [Action G I] (kind : I → Bool) : Prop where
  stable : ∀ (g : G) i, kind (g • i) = kind i
  orbit : ∀ i j, kind i = kind j → ∃ g : G, g • i = j

variable [Colored G kind]

namespace Tile

variable {r s t : Tile P T I kind} {z : T ⊕ P} {i : I}

def move (g : G) (t : Tile P T I kind) : Tile P T I kind where
  level := t.level
  puts z i := t.puts z (Inv.inv g • i)
  positions z := by
    rw [t.positions]
    constructor
    · rintro ⟨i,u⟩
      exact ⟨g • i,by rwa [cancelAct]⟩
    · rintro ⟨i,u⟩; exact ⟨_,u⟩
  typed := by
    intro x i e
    have h := t.typed e
    rwa [Colored.stable (kind := kind) (G := G)] at h
  single u v := actInjective (Inv.inv g) (t.single u v)
  faithful := t.faithful

theorem moved (g : G) (t : Tile P T I kind) (z i) :
    (t.move g).puts z (g • i) ↔ t.puts z i := by simp only [move,cancelAct]

instance : Action G (Tile P T I kind) where
  smul := move
  ident d := by
    symm
    refine determined rfl ?_
    intro z i u
    have k := (moved (1 : G) d z i).mpr u
    rwa [Action.ident] at k
  compose a b d := by
    refine determined rfl ?_
    intro z i u
    let j := Inv.inv (a*b) • i
    have h := (moved (a*b) d z j).mp (by rw [show (a*b) • j = i from undoAct _ _]; exact u)
    have k := (moved a (move b d) z (b • j)).mpr ((moved b d z j).mpr h)
    rwa [← Action.compose,show (a*b) • j = i from undoAct _ _] at k

theorem carryMove {f : P} (a : s.Along t f) (g : G) : (g • s).Along (g • t) f :=
  ⟨a.into,a.fromLevel,fun h => a.carry h⟩

instance : OrderedAction G (Tile P T I kind) where
  mono := by
    rintro g _ _ ⟨f,a⟩
    exact ⟨f,carryMove a g⟩

theorem moves (g : G) (t : Tile P T I kind) (i) :
    (g • t).contains (g • i) ↔ t.contains i :=
  exists_congr fun z => moved g t z i

theorem rigid (g : G) (t : Tile P T I kind) (h : (sites P T kind).Fix t g) : g • t = t := by
  symm
  refine determined rfl ?_
  intro z i u
  have k := (moved g t z i).mpr u
  rw [h _ ⟨_,u⟩] at k
  exact k

/-- Both assertions use the fact that each index sort has cardinality
strictly greater than a finite union of placements. -/
structure Room (P T G : Type 1) [Monoid T] [Order P] [Mul P] [System P T]
    [Group G] [Action G I] (kind : I → Bool) : Prop where
  fresh : ∀ t x y : Tile P T I kind, ∃ g : G, ∀ i, t.contains i →
    ¬ t.contains (g • i) ∧ ¬ x.contains (g • i) ∧ ¬ y.contains (g • i)
  extend : ∀ (s r : Tile P T I kind) (f : I → I), (∀ i, s.contains i ∨ r.contains i →
    kind i = kind (f i)) → (∀ i j, s.contains i ∨ r.contains i →
      s.contains j ∨ r.contains j → f i = f j → i = j) →
    ∃ g : G, ∀ i, s.contains i ∨ r.contains i → g • i = f i

theorem relabel {s : Tile P T I kind} (z : Room P T G kind) (e : s.level = t.level) : ∃ g : G, g • s = t := by
  classical
  let maps i j := ∃ x, s.puts x i ∧ t.puts x j
  have choose : ∀ i, ∃ j, s.contains i → maps i j := by
    intro i
    by_cases u : s.contains i
    · obtain ⟨x,k⟩ := u
      obtain ⟨j,d⟩ := (t.positions x).mp (e ▸ allowed k)
      exact ⟨j,fun _ => ⟨x,k,d⟩⟩
    exact ⟨i,fun h => False.elim (u h)⟩
  let f i := Classical.choose (choose i)
  have action : ∀ i, s.contains i ∨ s.contains i → maps i (f i) :=
    fun i h => Classical.choose_spec (choose i) (h.elim id id)
  have k : ∀ i, s.contains i ∨ s.contains i → kind i = kind (f i) := by
    intro i h
    obtain ⟨x,a,b⟩ := action i h
    exact (s.typed a).trans (t.typed b).symm
  have h : ∀ i j, s.contains i ∨ s.contains i →
      s.contains j ∨ s.contains j → f i = f j → i = j := by
    intro i j u w l
    obtain ⟨x,a,b⟩ := action i u
    obtain ⟨y,c,d⟩ := action j w
    rw [l] at b
    exact s.single (t.faithful b d ▸ a) c
  obtain ⟨g,v⟩ := z.extend s s f k h
  refine ⟨g,determined e ?_⟩
  intro x i u
  let j := Inv.inv g • i
  have l : s.puts x j := u
  have m : s.contains j ∨ s.contains j := .inl ⟨_,l⟩
  obtain ⟨y,c,d⟩ := action j m
  rw [← v j m,show g • j = i from undoAct _ _,← s.faithful l c] at d
  exact d

def indexSupply (supply : Room P T G kind) : Supply (Tile P T I kind) I G where
  toSites := sites P T kind
  moved := moves
  fresh := supply.fresh
  extend := by
    intro s r f e h
    apply supply.extend s r f _ h
    intro i u
    obtain ⟨g,eq⟩ := e i u
    rw [← eq,Colored.stable (kind := kind) (G := G)]

def ground (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
    (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind) :
    Ground (Tile P T I kind) I G where
  toSites := sites P T kind
  moved := moves
  rigidity := rigid
  spare := (indexSupply supply).finite
  patch := (indexSupply supply).patch
  amalgamate := fun a b h => pairCommon room two (.ofMeet a b h)
  triple := fun a b c d e f g h i => threeCommon room three
    (.ofMeet a b c) (.ofMeet d e f) (.ofMeet g h i)

variable (room : Fillable P T kind) (two : Builds P T DiagramForcing.Two)
  (three : Builds P T (Option DiagramForcing.Two)) (supply : Room P T G kind)

abbrev Full (d : Tile P T I kind) := d.level = 1

omit [Colored G kind] in
theorem freeSlot (h : t.Full) (x : T ⊕ P) : openAt t.level x := by
  rw [h]; exact openOne _

abbrev slot (t : Tile P T I kind) (h : t.Full) (x : T ⊕ P) := t.index x (freeSlot h _)

omit [Colored G kind] in
theorem commonSlot {f : P} (a : r.Along s f) (b : r.Along t f) (u : s.Full) (v : t.Full)
    (h : r.contains (s.slot u z)) : s.slot u z = t.slot v z := by
  obtain ⟨x,l⟩ := h
  have k := s.faithful (a.carry l) (s.placed (freeSlot u z))
  have d := b.carry l
  rw [k] at d
  exact (t.single (t.placed (freeSlot v z)) d).symm

theorem uniqueFull (s t : Tile P T I kind) (h : s.Full) (k : t.Full) (g : G)
    (e : ∀ v, g • s.slot h v = t.slot k v) : g • s = t := by
  symm
  refine determined (h.symm ▸ k) ?_
  intro x i v
  have a := (moved g s x _).mpr (s.placed (freeSlot h x))
  have b : g • s.slot h x = i := (e x).trans (idx_eq v _)
  unfold slot at b
  rw [b] at a
  exact a

def chart : (ground room two three supply).Chart Full (T ⊕ P) P where
  slot := slot
  inj := fun _ _ _ _ h => idx_inj h
  inside := fun d h v => d.idx_mem (freeSlot h v)
  fills := by
    rintro s u i ⟨x,h⟩
    exact ⟨x,idx_eq h _⟩
  aligned := by
    intro s t u v
    obtain ⟨g,rfl⟩ := relabel supply (s:=s) (t:=t) (u.trans v.symm)
    exact ⟨g,fun z => (idx_eq ((moved g s z _).mpr (s.placed (freeSlot u z)))
      (freeSlot v z)).symm⟩
  unique := uniqueFull
  tag := fun _ _ h _ => Classical.choose h
  common := by
    intro r s t a b h k e z u
    have p : r.Along s (Classical.choose a) := Classical.choose_spec a
    have l : r.Along t (Classical.choose b) := Classical.choose_spec b
    rw [← e] at l
    exact commonSlot p l h k u

theorem intersections (q : Tile P T I kind) : (ground room two three supply).Intersections q := by
  intro r s t h k
  obtain ⟨v,l,e,f,j⟩ := meeting (s := r.val) (r := s.val) (d := t.val) h k r.over s.over
  exact ⟨⟨v,l⟩,e,f,j⟩

variable {κ : Type 1} {q : Tile P T I kind}
  (R : Ground.Rows (ground room two three supply) κ q)

def quotientFamily (F : I → κ → Bool) : LocalClasses.Family (Ground.Above q) :=
  R.family F (intersections room two three supply q)

theorem recordBound (wide : (ground room two three supply).Wide κ Full)
    {F : I → κ → Bool} (generic : R.Resolves Full F) (r : Ground.Above q) :
    ∃ f : (quotientFamily room two three supply R F).atD r → P × (T ⊕ P) × Bits (T ⊕ P) κ,
      Function.Injective f :=
  R.bound (chart room two three supply) F wide generic r

end Tile
end
end DiagramForcing

#print axioms DiagramForcing.Tile.quotientFamily
#print axioms DiagramForcing.Tile.recordBound
