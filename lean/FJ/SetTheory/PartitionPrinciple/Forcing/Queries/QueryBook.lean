import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.OrdinalQuery

/-! Inputs to an assignment query. The only required tests on local
objects are inclusion of two named elements and the value of a
single local record. Quantification over names uses the old stock. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {D G M Ω W Z : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
  [Action G Ω] {S L : Display G Ω D M} {X : Names S W} {Y : Names L Z}
  {F : I → κ → Bool} {u : Ω}

namespace Query

def agrees (e : Query I κ) (p : Prop) :=
  (e.neg.either (.fact p)).both (e.either (.fact (¬p)))

@[simp] theorem holds_agrees {e : Query I κ} {p : Prop} :
    (e.agrees p).holds F ↔ (e.holds F ↔ p) := by
  rw [agrees,holds_both,holds_either,holds_either,holds,holds,holds]
  exact ⟨fun ⟨h,k⟩ => ⟨fun x => h.resolve_left (fun z => z x),fun y =>
    k.resolve_right (fun z => z y)⟩,fun h =>
    ⟨(Classical.em p).symm.imp_left (fun d => (not_congr h).mpr d),
     (Classical.em _).imp_left h.mpr⟩⟩

end Query

structure Book (I κ D W M : Type 1) where
  allow : W → Prop
  link : D → D → W → W → Query I κ
  stamp : D → W → M → Query I κ

namespace Book
variable (b : Book I κ D W M)

structure Correct (b : Book I κ D W M) (F : I → κ → Bool) (X : Names S W) (u : Ω) : Prop where
  unique : ∀ {r w x y}, X.means u r w x → X.means u r w y → x = y
  uses : ∀ {r w x}, X.means u r w x → b.allow w
  links : ∀ s r z w, (b.link s r z w).holds F ↔ ∃ (h : s ≤ r), ∃ y,
    X.means u s z y ∧ X.means u r w ((S.localAt u).inc h y)
  stamps : ∀ r w m, (b.stamp r w m).holds F ↔ ∃ x,
    X.means u r w x ∧ (S.read u).code x = m

def available (r : D) (w : W) (s : D) :=
  Query.any (Subtype b.allow) fun z => b.link s r z.val w

def exactAt (r : D) (w : W) (v : Vertex D) :=
  ((b.link r r w w).both (.fact (r = v.root))).both
    (Query.all D fun s => (b.available r w s).agrees (v.has s))

namespace Correct
variable {b : Book I κ D W M} (p : b.Correct F X u)
include p

theorem available {r w x} (a : X.means u r w x) (s : D) :
    (b.available r w s).holds F ↔ (S.localAt u).occurs x s := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨t,y,_,e⟩ := (p.links ..).mp h
    exact ⟨t,y,p.unique e a⟩
  rintro ⟨t,y,e⟩
  obtain ⟨z,h⟩ := X.enough u s y
  exact ⟨⟨z,p.uses h⟩,(p.links ..).mpr ⟨t,y,h,e.symm ▸ a⟩⟩

theorem exact_iff (r : D) (w : W) (v : Vertex D) :
    (b.exactAt r w v).holds F ↔
      ∃ x, X.means u r w x ∧ (S.localAt u).support x = v := by
  simp only [exactAt,Query.holds_both,Query.holds_all,Query.holds_agrees,p.links]
  constructor
  · rintro ⟨⟨⟨_,x,k,_⟩,e⟩,h⟩
    exact ⟨x,k,Vertex.ext e fun s => (p.available k s).symm.trans (h s)⟩
  rintro ⟨x,k,rfl⟩
  exact ⟨⟨⟨Order.rfl,x,k,by rwa [Family.unit]⟩,rfl⟩,fun s => p.available k s⟩

end Correct
end Book
end
end DiagramForcing
#print axioms DiagramForcing.Book.Correct.exact_iff
