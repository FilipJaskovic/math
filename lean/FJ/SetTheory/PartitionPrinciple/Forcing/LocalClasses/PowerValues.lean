import FJ.SetTheory.PartitionPrinciple.Forcing.Names.PowerClauses

/-! The power and fibre graphs evaluated after the diagram forcing.
All products in this file use the actual labels as points. -/
namespace LocalClasses
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection DiagramForcing
noncomputable section

variable {D I W Z : Type 1} [Order D]

open DiagramForcing.Ground Tokens Assemble

variable {C A : Type 1} {d : Cone D} {P O X : D → I → Prop}
  {S : Clauses C D I I} {active : C → Prop}

namespace Visible

def closed (P : D → I → Prop) := ∀ ⦃r t⦄, r ≤ t → ∀ ⦃i⦄, P r i → P t i

abbrev Pair (I : Type 1) := Packet PUnit.{2} DiagramForcing.Two I

def both (A : Type 1) (Q : A → Prop) (x : A × A) := Q x.1 ∧ Q x.2

def pair (f : I → A) (x : Pair I) := (f (x.data DiagramForcing.Two.lo),f (x.data DiagramForcing.Two.hi))

omit [Order D] in
theorem pair_inj (f : I → A) (fi : Function.Injective f) : Function.Injective (pair f) := by
  intro x y e
  apply Packet.ext (Subsingleton.elim _ _)
  intro b
  cases b
  · exact fi (congrArg Prod.fst e)
  exact fi (congrArg Prod.snd e)

theorem pairs (up : closed P) (d : Cone D) (f : I → A) :
    image (unionAt d (Arrays.packets PUnit.{2} DiagramForcing.Two P)) (pair f) =
      both A (image (unionAt d P) f) := by
  funext a
  apply propext
  constructor
  · rintro ⟨x,⟨r,z,h⟩,rfl⟩
    exact ⟨⟨_,⟨r,z,h DiagramForcing.Two.lo⟩,rfl⟩,⟨_,⟨r,z,h DiagramForcing.Two.hi⟩,rfl⟩⟩
  rintro ⟨⟨x,⟨r,z,h⟩,e⟩,⟨y,⟨s,k,v⟩,l⟩⟩
  obtain ⟨t,g,b,c⟩ := d.common _ _ z k
  let w : Pair I := ⟨PUnit.unit,fun b => match b with | .hi => y | .lo => x⟩
  refine ⟨w,⟨t,g,?_⟩,Prod.ext e l⟩
  intro n
  cases n
  · exact up b h
  exact up c v

theorem singleGraph (d : Cone D) (f : I → A) (fi : Function.Injective f)
    (h : Checked (simple P) (simple X) (S.slice active)) :
    Injects (image (unionAt d P) f) (image (unionAt d X) f)
      (S.denotation active d f f) := by
  rw [← Clauses.simple]
  exact (unionGraph d h).relabelled fi fi

theorem pairGraph (d : Cone D) (f : I → A) (fi : Function.Injective f)
    {T : Clauses C D (Pair I) I} (up : closed P)
    (h : Checked (simple (Arrays.packets PUnit.{2} DiagramForcing.Two P)) (simple X) (T.slice active)) :
    Injects (both A (image (unionAt d P) f)) (image (unionAt d X) f)
      (T.denotation active d (pair f) f) := by
  rw [← Clauses.simple,← pairs up]
  exact (unionGraph d h).relabelled (pair_inj f fi) fi


variable (d : Cone D) (f : I → A) (fi : Function.Injective f)
    (has : D → I → Prop)
    (cover : ∀ i, ∃ r, d.seen r ∧ has r i)

/-- A parent (or child) index in each diagram that contains it. -/
def part (Y : I → Prop) (r : D) (i : I) := has r i ∧ Y i

include cover in
theorem part_all (Y : I → Prop) :
    unionAt d (part has Y) = Y := by
  funext i
  apply propext
  constructor
  · rintro ⟨_,_,_,h⟩; exact h
  intro h
  obtain ⟨r,v,t⟩ := cover i
  exact ⟨r,v,t,h⟩

theorem keep (up : closed has) (Y : I → Prop) : closed (part has Y) :=
  fun _ _ h _ u => ⟨up h u.1,u.2⟩

def child (edges : D → I → I → Prop) (z y : A) :=
  ∃ r i j, d.seen r ∧ edges r i j ∧ f i = z ∧ f j = y

include fi in
theorem family (edges : D → I → I → Prop) (j : I) :
    image (unionAt d (fun r i => edges r i j)) f =
      fun z => child d f edges z (f j) := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,⟨r,v,h⟩,rfl⟩; exact ⟨r,i,j,v,h,rfl,rfl⟩
  rintro ⟨r,i,k,v,h,rfl,e⟩
  exact ⟨i,⟨r,v,fi e ▸ h⟩,rfl⟩

include fi cover in
theorem fibre (Y : I → Prop) (edges : D → I → I → Prop) (j : I)
    {T : Clauses C D I I}
    (h : Checked (simple (part has Y)) (simple fun r i => edges r i j) (S.slice active))
    (k : Checked (simple fun r i => edges r i j) (simple (part has Y)) (T.slice active)) :
    Injects (image Y f) (fun z => child d f edges z (f j)) (S.denotation active d f f) ∧
    Injects (fun z => child d f edges z (f j)) (image Y f) (T.denotation active d f f) := by
  have a := singleGraph d f fi h
  have b := singleGraph d f fi k
  rw [part_all d has cover,family d f fi edges j] at a b
  exact ⟨a,b⟩

include fi cover in
theorem square (Y : I → Prop) (up : closed has) {T : Clauses C D (Pair I) I}
    (h : Checked (simple (Arrays.packets PUnit.{2} DiagramForcing.Two (part has Y))) (simple (part has Y))
        (T.slice active)) :
    Injects (both A (image Y f)) (image Y f) (T.denotation active d (pair f) f) := by
  have a := pairGraph d f fi (keep has up Y) h
  rw [part_all d has cover] at a
  exact a

end Visible
end
end LocalClasses
#print axioms LocalClasses.Visible.fibre
#print axioms LocalClasses.Visible.square
