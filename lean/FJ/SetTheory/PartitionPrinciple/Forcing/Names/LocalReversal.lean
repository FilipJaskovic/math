import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.ComposeGraphs
import FJ.SetTheory.PartitionPrinciple.Forcing.Names.CohenNames

/-!
The two graph names selected by the case at the old support. In the
outer case use one injection into the children outside the enlarged
support. This latter input comes separately from the fibre argument.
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
variable {p : D}


variable {Z : Data J p q H κ M V A full} {R : Rows J κ q} {a : Marked J κ}
  {u : Ω} {d : Cone (Above q)}
namespace Arrays
open Rows.Presentation
variable (U : Arrays Z R a Ω)

abbrev outer (Z : Data J p q H κ M V A full) (u : Ω) (d : Cone (Above q)) :=
  (Z.window.outside Z.pos.fix).carrier u d

abbrev via (U : Arrays Z R a Ω) (e : a.dia = p) :=
  (Z.basis e).through U.sig.toReadout

abbrev parents (Z : Data J p q H κ M V A full) :=
  ((Z.parents.singles (Ω:=Ω) Z.pos.fix).labels Z.pos)

structure Double (M : Type 1) where
  pack : DiagramForcing.Two → (PUnit.{2} → M) → M
  inj : ∀ {a b x y}, pack a x = pack b y → a = b ∧ x = y

abbrev extra (Z : Data J p q H κ M V A full) (dbl : Double M) :=
  ((Z.window.outside (Ω:=Ω) Z.pos.fix).tagged Z.pos dbl.pack dbl.inj)


variable (e : a.dia = p) (T : R.Presentation U.sig M V A full)
  (c : Coding H Ω (Above q) M) (dbl : Double M)

structure Truths : Prop where
  first : c.Truth T.names (parents Z).names (U.via e)
  second : c.Truth (parents Z).names (domain Z.pos U.sig R).names (U.via e)
  wide : c.Truth T.names (top Z.parents Z.pos).names (U.via e)
  twice : c.Truth (extra Z dbl).names (domain Z.pos U.sig R).names (U.via e)

variable (k : Tested R (U.sig.bit u) d)

def Result :=
  U.Inside ∨
  (Certified c (U.via e) (T.realization k) ((parents Z).realization u d)
      (R.image (U.bit u) d) Z.parents.parent ∧
    Certified c (U.via e) ((parents Z).realization u d)
      ((domain Z.pos U.sig R).realization u d)
      Z.parents.parent (value (U.bit u) d R.domain)) ∨
  (Certified c (U.via e) (T.realization k)
      ((top Z.parents Z.pos).realization u d)
      (R.image (U.bit u) d) (fun i => Z.parents.parent i ∨ outer Z u d i) ∧
    Certified c (U.via e) ((extra Z dbl).realization u d)
      ((domain Z.pos U.sig R).realization u d)
      (Assemble.twoCopies (outer Z u d)) (value (U.bit u) d R.domain))

theorem results (h : Z.allChildren R.domain) (base : Supports p R.domain)
    (split : Z.choice a.bits R.domain) (t : U.Truths e T c dbl)
    (start : ∃ r, d.seen r) : U.Result e T c dbl k := by
  rcases U.casesOf h base split with s|⟨l,w⟩|y
  · exact .inl s
  · exact .inr (.inl ⟨intoParents c _ T _ Z.spread k l t.first,
      parentsIntoSubset c _ Z.pos k Z.parents w t.second⟩)
  · exact .inr (.inr ⟨intoBoth c _ T _ Z.spread k t.wide,
      outsideIntoSubset (w:=Z.window) c _ Z.pos k dbl.pack dbl.inj [PUnit.unit]
        (fun ⟨⟩ => List.mem_singleton_self _) start PUnit.unit y t.twice⟩)


omit [Action H Ω] [OrderedAction H (Above q)] in
theorem localTarget (pick : Test.Pick M) (x : I → Prop) (r : I → I → Prop)
    (L : Positions J q H M) (inside : ∀ i, x i → J.has q i) :
    ∃ j, Assemble.Injects (Assemble.image x r) x j :=
  Assemble.selectByCode pick x r
    (fun i m => L.pos ⟨q,Order.rfl⟩ i (inside i m))
    (fun i j _ _ => L.inj ⟨q,Order.rfl⟩ i j _ _)

theorem disjoint (i : I) (h : outer Z u d i) : ¬Z.parents.parent i := by
  obtain ⟨r,_,x,y⟩ := h
  exact fun l => y (Z.parents.retained r i x l)

theorem useResult (pick : Test.Pick M) (s : U.Result e T c dbl k)
    (room : ∃ j, Assemble.Injects Z.parents.parent (outer Z u d) j) :
    ∃ j, Assemble.Injects (R.image (U.bit u) d) (value (U.bit u) d R.domain) j := by
  rcases s with x|⟨l,w⟩|⟨l,w⟩
  · exact localTarget pick _ (fun i => value (U.bit u) d (R.row i)) Z.pos
      (fun i h => J.mono Z.over (x u d i h))
  · exact ⟨_,l.2.comp w.2⟩
  obtain ⟨f,hf⟩ := room
  exact ⟨_,Assemble.high disjoint l.2 hf w.2⟩

end Arrays
end Ground
end
end DiagramForcing

open DiagramForcing.Ground.Arrays
#print axioms results
#print axioms useResult
