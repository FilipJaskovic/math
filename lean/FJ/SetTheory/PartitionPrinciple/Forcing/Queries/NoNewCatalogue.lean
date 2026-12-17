import FJ.SetTheory.PartitionPrinciple.Forcing.Names.FreezeTables
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.PatternQuery
import FJ.SetTheory.PartitionPrinciple.Forcing.Activation
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.OldTables

/-! A negative control for the passage from ground tables to the
binary extension. Testing *all* tables recomputed from the final array
would include the following new adversary. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace Ground
namespace Catalogue
variable {full : D → Prop}

def contrary (F : I → κ → Bool) (k : κ) : Table J κ :=
  fun i => Value.close fun m => m.bit i k (!(F i k))

def blank : Table J κ := fun _ => Value.close fun _ => False

theorem never (i : I) (m : Marked J κ) : ¬ (blank i).holds m := by
  intro h
  obtain ⟨_,_,f⟩ := h m Order.rfl
  exact f

private theorem extend (wide : J.Wide κ full) {m : Marked J κ} {i : I} {k : κ} {b : Bool}
    (h : ∀ v, m.bit i k v → v = b) : ∃ u, m ≤ u ∧ u.bit i k b := by
  have g : m.bits.Agree (PatternQuery.atBit i k b) := by
    rintro _ _ _ _ a ⟨rfl,rfl,rfl⟩
    exact h _ a
  obtain ⟨c,d,e⟩ := Bits.combine g
  obtain ⟨u,f,_,a,_⟩ := wide.cover m d none
  refine ⟨u,f,?_⟩
  change u.bits.bit i k b
  rw [a]
  exact e i k b ⟨rfl,rfl,rfl⟩

theorem notDecided (wide : J.Wide κ full) (large : DiagramForcing.Ample κ I)
    (k : κ) {m : Marked J κ} (h : m.Live F) :
    ¬ Decided (contrary F k) blank m := by
  rintro (eq | ⟨i,a,_⟩ | ⟨i,a,_⟩)
  · obtain ⟨i,j⟩ := m.bits.misses large (fun i j => i = j)
      (fun _ _ _ m n => m.trans n.symm)
    obtain ⟨u,v,w⟩ := extend wide (m:=m) (i:=i) (k:=k) (b:=!(F i k))
      (fun _ z => False.elim (j i k _ z rfl))
    exact never i u ((eq u v i).mp (Value.close_intro (fun _ t => t.data w)))
  · obtain ⟨u,v,w⟩ := extend wide (i:=i) (k:=k) (b:=F i k) (m:=m)
      (fun _ z => (h _ _ _ z).symm)
    obtain ⟨x,y,t⟩ := a u v
    have s := x.clear (y.data w) t
    cases e : F i k <;> simp [e] at s
  · exact never i m a

theorem omitted (R : Rows J κ q) (wide : J.Wide κ full)
    (large : DiagramForcing.Ample κ I) (k : κ) (a : R.checks F) :
    ¬ (R.stock.allows (contrary F k) ∧ R.stock.allows blank) := by
  rintro ⟨u,v⟩
  obtain ⟨c,l,m,_,e,b⟩ := a ⟨q,Order.rfl⟩ _ _ u v
  have x : m.bits.Read F := e.symm ▸ l
  exact notDecided wide large k x b


theorem all_impossible (R : Rows J κ q) (wide : J.Wide κ full)
    (large : DiagramForcing.Ample κ I) (k : κ)
    (all : R.stock = (ListOfTables.all J κ).stock) : ¬ R.checks F := by
  intro h
  apply omitted R wide large k h
  rw [all]
  exact ⟨ListOfTables.all_stock _,ListOfTables.all_stock _⟩
end Catalogue
end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.Catalogue.all_impossible
