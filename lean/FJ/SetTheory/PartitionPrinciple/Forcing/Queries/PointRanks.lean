import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.BothPowers

/-! For each ordered pair of labels record the identifier from its exact
support. If every contraction retaining the first label retains the second,
the identifier distinguishes all the possible second labels at once. -/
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

open Arrays Rows.Presentation Language

variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}

open DiagramStage.Construction
namespace RowRank

abbrev Address (M I : Type 1) := Packet M PUnit.{2} I

def atIndex (i : I) (m : M) : Address M I := ⟨m,fun _ => i⟩

def tuple (i j : I) : Packet PUnit.{2} DiagramForcing.Two I :=
  ⟨PUnit.unit,fun | .lo => i | .hi => j⟩

def held (J : Ground D I G) (r : Above q) (i : I) := J.has r.val i

def universeOf (N : Positions J q H M) : Single J q H Ω where
  atD _ := held J
  has := id
  agree e k := ⟨fun _ => J.mono e k,fun _ => k⟩
  push a _ r i := by unfold held; rw [N.fix.acts,N.fix.index,J.moved]

variable [Capacity M] (N : Positions J q H M) (c : Coding H Ω (Above q) M)
    (u : Ω) {r s : Above q} {i j l : I}

def pairs (N : Positions J q H M) :=
  (universeOf (Ω:=Ω) N).tagged N (Setup.two M) Setup.two_inj

def item (a : J.has r.val i) (b : J.has r.val j) :
    ((pairs N).display.localAt u).atD r :=
  ⟨tuple i j,fun | .lo => a | .hi => b⟩

def rank (a : J.has r.val i) (b : J.has r.val j) :=
  (c.code (pairs N).display u).run (item N u (r:=r) a b)

theorem later (v : r ≤ s) (a : J.has r.val i) (b : J.has r.val j) :
    rank N c u (r:=s) (J.mono v a) (J.mono v b) = rank N c u (r:=r) a b :=
  (c.code (pairs N).display u).natural v (item N u (r:=r) a b)

theorem moved (g : H) (a : J.has r.val i) (b : J.has r.val j)
    (d : J.has (g • r).val (g • i)) (f : J.has (g • r).val (g • j)) :
    rank N c (g • u) (r:=g • r) d f = rank N c u (r:=r) a b := by
  have e : ((pairs N).display.act g u).atR (item N u (r:=r) a b) =
      item N (g • u) (r:=g • r) d f := by
    apply Subtype.ext
    exact Packet.ext rfl (by intro n; cases n <;> rfl)
  unfold rank
  rw [← e]
  exact c.keep (pairs N).display g _

def follows (J : Ground D I G) (r : Above q) (i j : I) :=
  ∀ s : Above q, s ≤ r → J.has s.val i → J.has s.val j

theorem detects (a : J.has r.val i) (b : J.has r.val j) (d : J.has r.val l)
    (m : follows J r i j) (n : follows J r i l)
    (e : rank N c u (r:=r) a b = rank N c u (r:=r) a d) : j = l := by
  let L := pairs (Ω:=Ω) N
  let S := L.display.localAt u
  have t {z : I} (k : J.has r.val z) (f : follows J r i z) (s : Above q) :
      (S.support (item N u (r:=r) a k)).has s ↔ s ≤ r ∧ J.has s.val i := by
    refine ((L.items u).occurs L.cap (item N u (r:=r) a k) s).trans ?_
    refine ⟨fun h => ⟨h.1,h.2 _ ⟨.lo,rfl⟩⟩,?_⟩
    rintro ⟨o,w⟩
    refine ⟨o,?_⟩
    rintro _ ⟨(_|_),rfl⟩
    · exact w
    exact f s o w
  have z : S.support (item N u (r:=r) a b) = S.support (item N u (r:=r) a d) :=
    Vertex.ext rfl fun s => (t b m s).trans (t d n s).symm
  have k := (c.code L.display u).separates z e
  exact congrArg (fun x : S.atD r => x.val.data .hi) k

end RowRank

end Ground
end
end DiagramForcing
