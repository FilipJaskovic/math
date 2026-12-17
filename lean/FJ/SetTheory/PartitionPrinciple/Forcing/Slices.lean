import FJ.SetTheory.PartitionPrinciple.Forcing.GroundBits
import FJ.SetTheory.PartitionPrinciple.Forcing.Descent

/-!
Local evaluations after fixing a binary array F. We only ask for a decision
at a ground pair on the given diagram whose assigned bits all occur in F.
The results in this file work for any F, including arrays for which some
general formulas are left undecided.
-/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G}

namespace Marked

variable {p q : Marked J κ} {F : I → κ → Bool}

def Live (F : I → κ → Bool) (p : Marked J κ) :=
  ∀ i k v, p.bit i k v → F i k = v

theorem Live.under (l : Live F q) (h : p ≤ q) : Live F p :=
  fun _ _ _ a => l _ _ _ (h.data a)

theorem Live.compatible (a : Live F p) (b : Live F q) : p.Agree q :=
  fun u v => (a _ _ _ u).symm.trans (b _ _ _ v)

theorem Live.combine (a : Live F p) (b : Live F q) {d : D} (h : p.dia ≤ d) (u : q.dia ≤ d) :
    ∃ t : Marked J κ, t.dia = d ∧ Live F t ∧ p ≤ t ∧ q ≤ t := by
  refine ⟨merge p q d h u (a.compatible b),rfl,?_,mergeBoth h u (a.compatible b)⟩
  exact fun i k v e => e.elim (a i k v) (b i k v)

theorem Live.visible (a : Live F p) (d : D) (h : p.dia ≤ d) :
    ∃ t : Marked J κ, t.dia = d ∧ Live F t ∧ p ≤ t := by
  obtain ⟨t,e,f,u,_⟩ := a.combine a h h
  exact ⟨t,e,f,u⟩

end Marked

abbrev Table (J : Ground D I G) (κ : Type 1) := Code (Marked J κ) I

namespace Ground

def Sees (F : I → κ → Bool) (r : D) (V : Value (Marked J κ)) :=
  ∃ p, p.dia = r ∧ Marked.Live F p ∧ V.holds p

def Supports (r : D) (A : Table J κ) :=
  (Marked.space J κ).Supports (Marked.bare J κ r) A

def Invariant (r : D) (V : Value (Marked J κ)) :=
  (Marked.space J κ).Invariant (Marked.bare J κ r) V

def Same (F : I → κ → Bool) (r : D) (A B : Table J κ) :=
  Sees F r (equals A B)

variable {F : I → κ → Bool} {r s t : D} {V : Value (Marked J κ)} {A B C : Table J κ}

theorem bareBelow {p : Marked J κ} (h : r ≤ p.dia) : Marked.bare J κ r ≤ p :=
  ⟨h,fun f => False.elim f⟩

theorem Sees.up (a : Sees F r V) (h : r ≤ s) : Sees F s V := by
  obtain ⟨p,e,u,hp⟩ := a
  obtain ⟨t,eq,v,pt⟩ := u.visible s (e.symm ▸ h)
  exact ⟨t,eq,v,V.stronger pt hp⟩

theorem Sees.down (a : Sees F s V) (h : r ≤ s) (support : Invariant r V) :
    Sees F r V := by
  obtain ⟨p,e,u,hp⟩ := a
  have le : Marked.bare J κ r ≤ p := bareBelow (e.symm ▸ h)
  exact ⟨_,rfl,u.under (Marked.restrict_face le).le,
    (Marked.space J κ).decide le support hp⟩

theorem Supports.up (a : Supports r A) (h : r ≤ s) : Supports s A :=
  (Marked.space J κ).supportsUp a (bareBelow h)

theorem Same.refl (F : I → κ → Bool) (r : D) (a : Table J κ) : Same F r a a :=
  ⟨Marked.bare J κ r,rfl,fun _ _ _ h => False.elim h,Equates.refl _ a⟩

theorem Same.symm (a : Same F r A B) : Same F r B A :=
  let ⟨p,e,u,k⟩ := a
  ⟨p,e,u,Equates.symm k⟩

theorem Same.chain (a : Same F r A B) (b : Same F r B C) : Same F r A C := by
  obtain ⟨p,h,e,u⟩ := a
  obtain ⟨q,j,k,v⟩ := b
  obtain ⟨w,d,l,pw,qw⟩ := e.combine k (d := r) (by rw [h]; exact Order.rfl)
    (by rw [j]; exact Order.rfl)
  exact ⟨w,d,l,(Equates.up u pw).chain (Equates.up v qw)⟩

theorem Same.up (a : Same F r A B) (h : r ≤ s) : Same F s A B := Sees.up a h

theorem Same.down (a : Same F s A B) (h : r ≤ s) (u : Supports r A) (v : Supports r B) :
    Same F r A B :=
  Sees.down a h ((Marked.space J κ).equalSupported u v)

theorem Same.label {i : I} (e : Same F r A B) (u : Sees F r (A i)) :
    Sees F r (B i) := by
  obtain ⟨p,h,a,v⟩ := e
  obtain ⟨q,j,b,w⟩ := u
  obtain ⟨t,d,l,pt,qt⟩ := a.combine b (d := r) (by rw [h]; exact Order.rfl)
    (by rw [j]; exact Order.rfl)
  exact ⟨t,d,l,(v _ pt i).mp ((A i).stronger qt w)⟩

/-- An admissible collection of names. For applications in the first
extension keep only ground codes. The mix is constructed using ground
parameters, no choice in the symmetric submodel is involved. -/
structure Stock (J : Ground D I G) (κ : Type 1) where
  allows : Table J κ → Prop
  mixing : ∀ {A}, allows A → ∀ p s, allows ((Marked.space J κ).mix p s A)

theorem Same.descend (N : Stock J κ) (ha : N.allows A) (hb : Supports s A)
    (hc : Supports r B) (st : s ≤ t) (rt : r ≤ t) (h : Same F t A B)
    {p : D} (ps : p ≤ s) (pr : p ≤ r) (e : J.Separated p s r) :
    ∃ C, N.allows C ∧ Supports p C ∧ Same F s A C ∧ Same F r B C := by
  obtain ⟨w,d,l,v⟩ := h
  let Z := Marked.space J κ
  let p' := Marked.bare J κ p
  let s' := Marked.bare J κ s
  let r' := Marked.bare J κ r
  have ps' : p' ≤ s' := bareBelow ps
  have pr' : p' ≤ r' := bareBelow pr
  have st' : s' ≤ w := bareBelow (d.symm ▸ st)
  have rt' : r' ≤ w := bareBelow (d.symm ▸ rt)
  obtain ⟨u,a,b⟩ := Z.descend ps' pr' e st' rt' hb hc v
  exact ⟨_,N.mixing ha _ _,u,⟨_,rfl,l.under (Z.face_le (Z.cut_face st')),a⟩,
    ⟨_,rfl,l.under (Z.face_le (Z.cut_face rt')),b⟩⟩

end Ground
end DiagramForcing
#print axioms DiagramForcing.Ground.Same.descend
