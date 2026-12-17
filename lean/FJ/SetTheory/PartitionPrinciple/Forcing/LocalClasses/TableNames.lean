import FJ.SetTheory.PartitionPrinciple.Forcing.Names.OrbitGraphs

/-!
Keep the product name for each token, including the domain and the
rows, as a literal membership test. The additional restriction to a
label in a placement does not remove a member from the domain.
-/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

variable {C A : Type 1}

/-- C is the original set of marked conditions, W the fixed set of
tables, D the diagrams extending the support, and X the domain table. -/
structure Ledger (L : Language D I W) (C : Type 1) where
  X : W
  has : D → I → Prop
  mono : ∀ {r t}, r ≤ t → ∀ {i}, has r i → has t i
  diagram : C → D → Prop
  active : C → Prop
  clause : W → I → C → Prop
  spelling : ∀ r w i, L.read r w i ↔ ∃ m, diagram m r ∧ active m ∧ clause w i m
  listed : ∀ r i, L.domain r i ↔ has r i ∧ L.read r X i

namespace Ledger
open Assemble

variable {L : Language D I W} (B : Ledger L C)
  (d : Cone D) (f : I → A)

/-- Literal interpretation of a table name in the product. -/
def accepts (w : W) (i : I) :=
  ∃ m r, d.seen r ∧ B.diagram m r ∧ B.active m ∧ B.clause w i m

def evaluation (w : W) (z : A) :=
  ∃ m r i, d.seen r ∧ B.diagram m r ∧ B.active m ∧ B.clause w i m ∧ f i = z

theorem accepts_iff (w : W) (i : I) : B.accepts d w i ↔ L.contains d w i := by
  constructor
  · rintro ⟨m,r,h,a,b,c⟩
    exact ⟨r,h,(B.spelling ..).mpr ⟨m,a,b,c⟩⟩
  rintro ⟨r,h,p⟩
  obtain ⟨m,a,b,c⟩ := (B.spelling ..).mp p
  exact ⟨m,r,h,a,b,c⟩

theorem names (w : W) : rename f (L.contains d w) = B.evaluation d f w := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨m,r,a,b,c,e⟩ := (B.accepts_iff d w i).mpr h
    exact ⟨m,r,i,a,b,c,e,rfl⟩
  rintro ⟨m,r,i,a,b,c,e,rfl⟩
  exact ⟨i,(B.accepts_iff d w i).mp ⟨m,r,a,b,c,e⟩,rfl⟩

theorem domain (cover : ∀ i, ∃ r, d.seen r ∧ B.has r i) :
    L.set d = B.accepts d B.X := by
  funext i
  apply propext
  rw [B.accepts_iff]
  constructor
  · rintro ⟨r,h,p⟩
    exact ⟨r,h,((B.listed ..).mp p).2⟩
  rintro ⟨r,h,p⟩
  obtain ⟨s,t,v⟩ := cover i
  obtain ⟨u,k,a,b⟩ := d.common _ _ h t
  exact ⟨u,k,(B.listed ..).mpr ⟨B.mono b v,L.later a p⟩⟩


variable (fi : Function.Injective f)

/-- A binary relation read as rows indexed by label names. -/
def related (a z : A) := ∃ i, f i = a ∧ B.evaluation d f (L.row i) z

include fi in
theorem row_eq (i : I) : B.evaluation d f (L.row i) = B.related d f (f i) := by
  funext z
  apply propext
  constructor
  · exact fun k => ⟨i,rfl,k⟩
  rintro ⟨j,h,k⟩
  exact fi h ▸ k

theorem domain_eq (cover : ∀ i, ∃ r, d.seen r ∧ B.has r i) :
    image (L.set d) f = B.evaluation d f B.X := by
  rw [B.domain d cover,show B.accepts d B.X = L.contains d B.X from
    funext (fun _ => propext (B.accepts_iff ..))]
  exact B.names d f _

variable {T P P' : Type 1} [Order T] {back : T → D} {has : T → I → Prop}
  {small : I → Prop} {par out : D → I → Prop} {alt F : T → I → Prop}
  {b : DiagramForcing.Ground.Arrays.Grounds P D W I} {a : Clauses P' T I I}
  {active : P → Prop} {active' : P' → Prop} {e : Cone T}
open Language Tokens

include fi in
theorem certify (link : FibreLink back has par out alt F)
    (main : L.casesAt small par out (atFirst b active))
    (other : Checked (simple alt) (simple F) (a.slice active'))
    (keep : ∀ t i, has t i → B.has (back t) i)
    (along : ∀ t, e.seen t → d.seen (back t))
    (cover : ∀ i, ∃ t, e.seen t ∧ has t i) (generic : L.meets d) :
    (atSecond b a active active' d e f (B.evaluation d f)).certificate
      (B.evaluation d f B.X) (B.related d f)
      (image small f) (image (unionAt d par) f) (image (unionAt d out) f) ∧
      ∀ z, image (unionAt d out) f z → ¬ image (unionAt d par) f z := by
  have k : ∀ i, ∃ r, d.seen r ∧ B.has r i := by
    intro i
    obtain ⟨t,h,u⟩ := cover i
    exact ⟨_,along t h,keep _ _ u⟩
  rw [← B.domain_eq d f k]
  exact atValues b a active active' d e f _ L link main other along cover generic fi
    (B.related d f) (B.names d f) (fun i _ => B.row_eq d f fi i)

end Ledger
end
end LocalClasses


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
variable {p : D}

namespace Rows

variable (R : Rows J κ q) (wide : J.Wide κ full) (k : R.Resolves full F)
  (checked : R.checks F)

/-- Only the literal domain table, support test and marked nodes. -/
def ledger : Ledger (R.language wide k checked) (Marked J κ) where
  X := R.domain
  has r := J.has r.val
  mono := fun h _ w => J.mono h w
  diagram m r := m.dia = r.val
  active m := m.Live F
  clause w i m := (w i).holds m
  spelling _ _ _ := Iff.rfl
  listed _ _ := Iff.rfl

end Rows
end Ground
end
end DiagramForcing
#print axioms LocalClasses.Ledger.certify
#print axioms DiagramForcing.Ground.Rows.ledger
