import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.AtomicAction

/-! Use the marked conditions to compute atomic values for ordinary
names over the product. Prove covariance and the dense basis property
for this exact choice of clauses. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

open SymmetricTree
open LiftedProbe.Order (trans)
namespace ProductName

structure Extends (a b : Node D I κ) : Prop where
  bits : a.bits.Extends b.bits
  dia : a.dia ≤ b.dia

instance : Order (Node D I κ) where
  le := Extends
  rfl := ⟨fun _ _ _ a => a,Order.rfl⟩
  trans h k := ⟨fun _ _ _ a => k.bits _ _ _ (h.bits _ _ _ a),trans h.dia k.dia⟩
  antisymm := by
    rintro ⟨c,p⟩ ⟨b,t⟩ h k
    exact Node.mk.injEq _ _ _ _ |>.mpr ⟨Bits.ext
      (fun i j v => ⟨h.bits i j v,k.bits i j v⟩),Order.antisymm h.dia k.dia⟩

instance : OrderedAction G (Node D I κ) where
  mono g _ _ h := ⟨Bits.shiftExtends g h.bits,OrderedAction.mono g h.dia⟩

variable {p r : Marked J κ}

theorem mark_le : mark p ≤ mark r ↔ p ≤ r :=
  ⟨fun a => ⟨a.dia,fun h => a.bits _ _ _ h⟩,fun a => ⟨fun _ _ _ h => a.data h,a.dia⟩⟩

def atoms (J : Ground D I G) (κ : Type 1) :
    SymmetricTree.Basis (Marked J κ) (Node D I κ) where
  above m c := c ≤ mark m
  mono h := fun a => trans a (mark_le.mpr h)

theorem atoms_move : (atoms J κ).covariance G :=
  fun g p c => move_le (p:=c) (q:=mark p) g

def marked (F : I → κ → Bool) (d : Cone D) : Cone (Marked J κ) where
  seen p := on F d (mark p)
  common := by
    rintro p r ⟨(c : p.Live F),v⟩ ⟨(b : r.Live F),u⟩
    obtain ⟨t,k,s,a⟩ := d.common _ _ v u
    obtain ⟨m,e,l,h,o⟩ := c.combine b s a
    exact ⟨m,⟨l,show d.seen m.dia from e.symm ▸ k⟩,h,o⟩

def carry (J : Ground D I G) (c : Bits I κ) (p : D) :=
  ∀ i k v, c.bit i k v → J.has p i

variable {full : D → Prop}

theorem carry_dense (wide : J.Wide κ full) (c : Bits I κ) (p : D) :
    DenseHere p (carry J c) := by
  intro t _
  obtain ⟨r,h,_,k,_⟩ := wide t c none
  exact ⟨r,h,k⟩

theorem mark_dense (wide : J.Wide κ full) (c : Node D I κ) :
    ∃ p : Marked J κ, c ≤ mark p := by
  obtain ⟨r,h,_,k,_⟩ := wide c.dia c.bits none
  exact ⟨⟨r,c.bits.bit,c.bits.clear,fun l => k _ _ _ l,c.bits.thin⟩,
    fun _ _ _ l => l,h⟩

def Below (d : Cone D) := ∀ r s, r ≤ s → d.seen s → d.seen r

theorem realized (F : I → κ → Bool) (d : Cone D) (nonempty : ∃ r, d.seen r) (l : Below d)
    (cover : ∀ c : Bits I κ, ∃ p, d.seen p ∧ carry J c p) :
    (atoms J κ).realized (marked F d) (on F d) := by
  intro s
  cases s with
  | none =>
    obtain ⟨r,v⟩ := nonempty
    exact ⟨fun _ => ⟨Marked.bare J κ r,⟨fun _ _ _ a => a.elim,v⟩,trivial⟩,fun _ => trivial⟩
  | some c =>
    constructor
    · rintro ⟨u,h⟩
      obtain ⟨p,k,f⟩ := cover c.bits
      obtain ⟨t,v,a,b⟩ := d.common _ _ h k
      exact ⟨⟨t,c.bits.bit,c.bits.clear,fun g => J.mono b (f _ _ _ g),c.bits.thin⟩,
        ⟨u,v⟩,fun _ _ _ g => g,a⟩
    rintro ⟨p,⟨u,h⟩,(e : c ≤ mark p)⟩
    exact ⟨fun _ _ _ g => u _ _ _ (e.bits _ _ _ g),l _ _ e.dia h⟩

def lift (J : Ground D I G) (A : Marked J κ → Prop) (c : Node D I κ) :=
  ∃ m, c = mark m ∧ A m

theorem test_dense (wide : J.Wide κ full) (A : Marked J κ → Prop) (c : Node D I κ) :
    DenseHere c (lift J (SymmetricTree.Basis.testAt A)) := by
  intro t _
  obtain ⟨p,e⟩ := mark_dense wide t
  obtain ⟨r,h,u⟩ := SymmetricTree.Basis.dense_test p A p Order.rfl
  exact ⟨_,trans e (mark_le.mpr h),r,rfl,u⟩

theorem test_read {A : Marked J κ → Prop}
    (h : ∃ c, on F d c ∧ lift J (SymmetricTree.Basis.testAt A) c) :
    SymmetricTree.Basis.tests (marked F d) A := by
  obtain ⟨c,w,m,rfl,l⟩ := h
  exact ⟨m,w,l⟩
end ProductName
end
end DiagramForcing
open DiagramForcing.ProductName
#print axioms atoms_move
#print axioms realized
#print axioms test_dense
