import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.QueryBook

/-! Computing a local identifier with a query for each path entry.
The disjunction in rank uses just the ground sequences of codes. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {D G M Ω W Z : Type 1} [Order D] [Group G] [Action G D] [OrderedAction G D]
  [Action G Ω] {S L : Display G Ω D M} {X : Names S W} {Y : Names L Z}
  {F : I → κ → Bool} {u : Ω}

structure Recipe (I κ D M : Type 1) [Order D] where
  route : Vertex D → Nat → D → Query I κ
  encode : (Nat → Option M) → M
  order : Query.Orders M

structure Recipe.Correct (a : Recipe I κ D M) (F : I → κ → Bool)
    (c : Coding G Ω D M) (u : Ω) : Prop where
  paths : ∀ v n s, (a.route v n s).holds F ↔ (c.routes u).atV v n = s
  codes : a.encode = c.encoder.run
  slots : ∃ (r : Initial M) (o : Assemble.WellOrdered M),
    r.pick = o.take ∧ c.slots = r.slots ∧ a.order = Rule.orders r o

namespace Book
variable (b : Book I κ D W M)

def localRead (r : D) (w : W) (s : D) : Option M → Query I κ
  | none => (b.available r w s).neg
  | some m => Query.any (Subtype b.allow) fun z =>
      (b.link s r z.val w).both (b.stamp s z.val m)

def pathRead (a : Recipe I κ D M) (r : D) (w : W) (v : Vertex D)
    (t : Nat → Option M) :=
  Query.everyNat fun i => Query.any D fun s =>
    (a.route v i s).both (b.localRead r w s (t i))

def rank (a : Recipe I κ D M) (r : D) (w : W) (v : Vertex D) (m : M) :=
  (b.exactAt r w v).both (Query.any (Nat → Option M) fun t =>
    (b.pathRead a r w v t).both (.fact (a.encode t = m)))

def occupied (a : Recipe I κ D M) (v : Vertex D) (m : M) :=
  Query.any (Subtype b.allow) fun w => b.rank a v.root w.val v m

namespace Correct
variable {b : Book I κ D W M} (p : b.Correct F X u)
    {a : Recipe I κ D M} {c : Coding G Ω D M} (ok : a.Correct F c u)
include p

theorem read_iff {r w x} (k : X.means u r w x) (s : D) (m : Option M) :
    (b.localRead r w s m).holds F ↔ (S.read u).read x s = m := by
  cases m with
  | none =>
    rw [localRead,Query.holds,p.available k,Reading.read]
    split
    · simp [*]
    · simp [*]
  | some m =>
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨l,t⟩ := Query.holds_both.mp h
      obtain ⟨g,y,mz,v⟩ := (p.links ..).mp l
      obtain ⟨y',my',e⟩ := (p.stamps ..).mp t
      rw [←p.unique mz my'] at e
      rw [←p.unique v k,Reading.known,e]
    intro h
    have y : (S.localAt u).occurs x s := by
      apply Classical.byContradiction
      intro n
      rw [Reading.read,dif_neg n] at h
      contradiction
    obtain ⟨e,z,t⟩ := y
    obtain ⟨v,mz⟩ := X.enough u s z
    rw [←t,Reading.known] at h
    exact ⟨⟨v,p.uses mz⟩,Query.holds_both.mpr
      ⟨(p.links ..).mpr ⟨e,z,mz,t.symm ▸ k⟩,(p.stamps ..).mpr ⟨z,mz,Option.some.inj h⟩⟩⟩

include ok
theorem path_iff {r w x v} (k : X.means u r w x)
    (d : (S.localAt u).support x = v) (t : Nat → Option M) :
    (b.pathRead a r w v t).holds F ↔ (S.read u).seq (c.routes u) x = t := by
  rw [pathRead,Query.holds_everyNat]
  subst v
  constructor
  · intro k'
    funext i
    obtain ⟨s,h⟩ := k' i
    obtain ⟨z,l⟩ := Query.holds_both.mp h
    rw [Reading.seq,(ok.paths ..).mp z]
    exact (p.read_iff k ..).mp l
  intro e i
  exact ⟨_,Query.holds_both.mpr
    ⟨(ok.paths ..).mpr rfl,(p.read_iff k ..).mpr (congrFun e i)⟩⟩

theorem rank_iff (r : D) (w : W) (v : Vertex D) (m : M) :
    (b.rank a r w v m).holds F ↔
    ∃ x, X.means u r w x ∧ (S.localAt u).support x = v ∧ (c.code S u).run x = m := by
  rw [rank,Query.holds_both,p.exact_iff]
  constructor
  · rintro ⟨⟨x,k,d⟩,t,h⟩
    obtain ⟨e,l⟩ := Query.holds_both.mp h
    have e' := (p.path_iff ok k d _).mp e
    change a.encode t = m at l
    rw [ok.codes,←e'] at l
    exact ⟨x,k,d,l⟩
  rintro ⟨x,k,d,rfl⟩
  refine ⟨⟨x,k,d⟩,_,Query.holds_both.mpr ⟨(p.path_iff ok k d _).mpr rfl,?_⟩⟩
  rw [Query.holds,ok.codes]
  rfl

theorem used_iff (v : Vertex D) (m : M) :
    (b.occupied a v m).holds F ↔ (c.code S u).used v m := by
  constructor
  · rintro ⟨w,k⟩
    obtain ⟨x,_,d,e⟩ := (p.rank_iff ok ..).mp k
    exact ⟨⟨x,d⟩,e⟩
  rintro ⟨x,e⟩
  obtain ⟨w,k⟩ := X.enough u v.root x.val
  exact ⟨⟨w,p.uses k⟩,(p.rank_iff ok ..).mpr ⟨x.val,k,x.property,e⟩⟩

end Correct
end Book
end
end DiagramForcing
#print axioms DiagramForcing.Book.Correct.used_iff
