import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FiniteNames

/-! Binary labels are set names over the full product. Represent a
subset name by all marked clauses that assert a membership. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

structure Node (D I κ : Type 1) where
  bits : Bits I κ
  dia : D

instance : Action G (Node D I κ) where
  smul g p := ⟨g • p.bits,g • p.dia⟩
  ident p := by
    change Node.mk ((1 : G) • p.bits) ((1 : G) • p.dia) = _
    rw [Action.ident,Action.ident]
  compose a b p := by
    change Node.mk ((a*b) • p.bits) ((a*b) • p.dia) = _
    rw [Action.compose,Action.compose]
    rfl

namespace ProductName

def on (F : I → κ → Bool) (d : Cone D) (p : Node D I κ) := p.bits.Read F ∧ d.seen p.dia

def mark (m : Marked J κ) : Node D I κ := ⟨m.bits,m.dia⟩
theorem mark_shift (g : G) (m : Marked J κ) : mark (g • m) = g • mark m := rfl

abbrev L (κ : Type 1) := Form.set (.check κ)
abbrev S (κ : Type 1) := Form.set (L κ)

def oneBit (i : I) (k : κ) : Bits I κ where
  bit x y b := x = i ∧ y = k ∧ b = true
  clear a b := a.2.2.trans b.2.2.symm
  thin := ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun _ => some (i,k),by rintro _ _ _ ⟨rfl,rfl,_⟩; exact ⟨0,rfl⟩⟩


/-- The name mentions only singleton binary conditions. This keeps its
branches fixed even if the surrounding universe has new small conditions. -/
def label (i : I) : (L κ).Raw (Node D I κ) := fun p k => p.bits = oneBit i k
def reads (F : I → κ → Bool) (i : I) (k : κ) := F i k = true

omit [Order D] [OrderedAction G D] in
theorem oneBit_shift (g : G) (i : I) (k : κ) :
    g • oneBit i k = oneBit (g • i) k := by
  apply Bits.ext
  intro x y b
  change (Inv.inv g • x = i ∧ y = k ∧ b = true) ↔ (x = g • i ∧ y = k ∧ b = true)
  apply and_congr_left'
  exact ⟨fun h => (undoAct g x).symm.trans (congrArg (g • ·) h),
    fun h => h ▸ cancelAct g i⟩

omit [Order D] [OrderedAction G D] in
theorem label_shift (g : G) (i : I) :
    (L κ).shift g (label (D:=D) i) = label (g • i) := by
  funext p k
  apply propext
  change Inv.inv g • p.bits = oneBit i k ↔ p.bits = oneBit (g • i) k
  rw [← oneBit_shift]
  exact ⟨fun h => (undoAct g _).symm.trans (congrArg (g • ·) h),
    fun h => h ▸ cancelAct g _⟩

theorem label_fixed {i : I} (h : J.has q i) :
    Form.Supports (G:=G) J.Fix q (L κ) (label (D:=D) i) := by
  intro g e
  rw [label_shift,e i h]

theorem label_HS {i : I} (h : ∃ p, J.has p i) :
    (L κ).HS (G:=G) J.Fix (label (D:=D) i) := by
  obtain ⟨p,a⟩ := h
  exact ⟨⟨p,label_fixed a⟩,fun _ _ _ => trivial⟩

theorem label_eval (t : ∃ r, d.seen r) (i : I) :
    (L κ).eval (on F d) (label i) = reads F i := by
  funext k
  apply propext
  constructor
  · rintro ⟨c,y,h,f,w⟩
    change y = k at w
    have r : c.bits.bit i y true := by
      change c.bits = oneBit i y at f
      rw [f]
      exact ⟨rfl,rfl,rfl⟩
    exact w ▸ h.1 i y _ r
  · intro r
    obtain ⟨a,u⟩ := t
    refine ⟨⟨oneBit i k,a⟩,k,⟨?_,u⟩,rfl,rfl⟩
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact r

theorem injective (h : Function.Injective F) : Function.Injective (reads F) := by
  intro i j a
  apply h
  funext k
  have b := congrFun a k
  unfold reads at b
  cases f : F i k <;> cases e : F j k <;> try rfl
  all_goals simp_all

def table (w : Table J κ) : (S κ).Raw (Node D I κ) :=
  (L κ).build mark (fun m i => (w i).holds m) label

theorem table_shift (g : G) (w : Table J κ) :
    (S κ).shift g (table w) = table (send g w) := by
  refine Form.build_shift g _ ?_ ?_
  · intro p i h
    exact ⟨g • p,g • i,rfl,(sent g w p i).mpr h,(label_shift _ _).symm⟩
  rintro _ _ ⟨p,i,rfl,h,rfl⟩
  have v := sent g w (Inv.inv g • p) (Inv.inv g • i)
  rw [undoAct,undoAct] at v
  exact ⟨Inv.inv g • p,Inv.inv g • i,rfl,v.mp h,(label_shift _ _).symm⟩

theorem table_HS (cover : ∀ i, ∃ r, J.has r i)
    {w : Table J κ} (s : Ground.Supports q w) :
    (S κ).HS (G:=G) J.Fix (table w) := by
  refine Form.build_HS _ (r:=q) ?_ (fun _ i _ => label_HS (cover i))
  intro g e
  change (S κ).shift g (table w) = table w
  rw [table_shift,s g e]



def value (F : I → κ → Bool) (d : Cone D) (w : Table J κ) (z : κ → Prop) :=
  ∃ m i, d.seen m.dia ∧ Marked.Live F m ∧ (w i).holds m ∧ reads F i = z

theorem table_eval (t : ∃ r, d.seen r) (w : Table J κ) :
    (S κ).eval (on F d) (table w) = value F d w := by
  funext z
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨m,i,⟨h,k⟩,a,b⟩
    exact ⟨m,i,k,h,a,(label_eval t i).symm.trans b⟩
  rintro ⟨m,i,h,k,a,b⟩
  exact ⟨m,i,⟨k,h⟩,a,(label_eval t i).trans b⟩

theorem ledger_eval (R : Ground.Rows J κ q) {full : D → Prop} (wide : J.Wide κ full)
    (k : R.Resolves full F) (checked : R.checks F) (t : ∃ r, d.seen r) :
    (fun w => (S κ).eval (on F d) (table (J:=J) w)) =
    (R.ledger wide k checked).all Marked.dia d (reads F) :=
  funext (table_eval t)

end ProductName
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.label_HS
#print axioms DiagramForcing.ProductName.table_HS
#print axioms DiagramForcing.ProductName.ledger_eval
