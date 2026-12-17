import FJ.SetTheory.PartitionPrinciple.Forcing.LabelSupply

/-!
Decide whether a witness is possible over the supported placement.
If it is, the projection of successful witnesses is dense below the
restricted binary condition. The witness need not be preserved by
strengthening and there is no genericity axiom in the decision lemma.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection LocalClasses
noncomputable section

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {g : G} {F F' : I → κ → Bool}

namespace Ground
variable {H Ω M V A : Type 1} {full : D → Prop} [Group H] [Action H Ω] [Action H I]
  [Action H (Above q)] [OrderedAction H (Above q)]
variable {p : D} {a b : Marked J κ}

def Witnessed (X : Table J κ) (ok : D → I → Prop) (c : Bits I κ) :=
  ∃ t : Marked J κ, ∃ i, ok t.dia i ∧ (X i).holds t ∧ t.bits.Extends c

def Off (p : D) (P : Marked J κ → Prop) (c : Bits I κ) :=
  ∀ t, p ≤ t.dia → c.Agree t.bits → ¬ P t

def Avoids (p : D) (X : Table J κ) (ok : D → I → Prop) (c : Bits I κ) :=
  Off p (fun t => ∃ i, ok t.dia i ∧ (X i).holds t) c

variable {X : Table J κ} {ok : D → I → Prop}

theorem Avoids.up {c e : Bits I κ} (h : Avoids p X ok c) (u : c.Extends e) :
    Avoids p X ok e :=
  fun t s w => h t s (fun l => w (u _ _ _ l))

theorem Avoids.none (h : Avoids p X ok a.bits)
    (e : ∀ t i, ok t i → p ≤ t) (l : a.Live F) : ¬Example X ok F := by
  rintro ⟨t,i,u,y,c⟩
  exact h _ (e _ _ u) (l.compatible y) ⟨i,u,c⟩

theorem Witnessed.example {c : Bits I κ} (l : c.Read F) (h : c.Dense (Witnessed X ok))
    (m : c.Meets F (Witnessed X ok)) : Example X ok F := by
  obtain ⟨d,u,t,i,x,y,v⟩ := m l h
  exact ⟨t,i,x,fun j k b z => u _ _ _ (v j k b z),y⟩

theorem decideAt (wide : J.Wide κ full) (base : a.dia = p)
    (sup : Supports p X)
    (perm : ∀ (g : G), J.Fix p g → ∀ t i, ok t i → ok (g • t) (g • i)) :
    ∃ b : Marked J κ, a ≤ b ∧ b.dia = p ∧
      (Avoids p X ok b.bits ∨ b.bits.Dense (Witnessed X ok)) := by
  by_cases h : ∃ t : Marked J κ, p ≤ t.dia ∧ a.Agree t ∧ ∃ i, ok t.dia i ∧ (X i).holds t
  · obtain ⟨t,u,w,i,c,y⟩ := h
    have atp : a.dia ≤ t.dia := base.symm ▸ u
    let m := Marked.merge a t _ atp Order.rfl w
    obtain ⟨l,r⟩ := Marked.mergeBoth (p:=a) (q:=t) atp Order.rfl w
    let b := Marked.restrict m a
    refine ⟨b,Marked.restrict_le l,base,.inr ?_⟩
    intro d e
    obtain ⟨v,k,_,vd,_⟩ := wide.cover b e none
    obtain ⟨g,z,f,_,vz,mz⟩ := (Marked.space J κ).copy (Marked.restrict_face l) k
    have fp : J.Fix p g := base ▸ (show J.Fix a.dia g from f)
    have m' := (sent g X t i).mpr y
    rw [sup g fp] at m'
    have tz := trans (OrderedAction.mono g r) mz
    refine ⟨z.bits,?_,g • t,g • i,perm g fp _ _ c,m',fun _ _ _ a => tz.data a⟩
    rw [← vd]
    exact fun _ _ _ a => vz.data a
  exact ⟨a,Order.rfl,base,.inl (fun t u w e => h ⟨t,u,w,e⟩)⟩

end Ground
end
end DiagramForcing
#print axioms DiagramForcing.Ground.decideAt
