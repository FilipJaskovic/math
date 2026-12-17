import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ClassQuery

/-! Queries for the component stabilizer. Pattern equality is tested
by exhibiting a matrix of truncated observations. At a small cut
the entire matrix belongs to the ground. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
noncomputable section
variable {I κ : Type 1}
variable {G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
  {F : I → κ → Bool}

namespace PatternQuery
open Assemble (WellOrdered)

def atBit (i : I) (k : κ) (b : Bool) : Bits I κ where
  bit x y c := x = i ∧ y = k ∧ c = b
  clear a d := a.2.2.trans d.2.2.symm
  thin := ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun _ => some (i,k),by rintro _ _ _ ⟨rfl,rfl,_⟩; exact ⟨0,rfl⟩⟩

theorem atBit_iff (i : I) (k : κ) (b : Bool) :
    (atBit i k b).Read F ↔ F i k = b :=
  ⟨fun h => h i k b ⟨rfl,rfl,rfl⟩,by intro h; rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact h⟩

variable [Cuts κ] (T : Template G I) (f : I → I)

abbrev Matrix (b : κ) := Nat → Nat → {k // k ≤ b} → Bool

def obs (b : κ) (g : G) (m : Matrix b) :=
  Query.everyNat fun i => Query.everyNat fun j => Query.all {k // k ≤ b} fun k =>
    Query.atom (atBit (f (g • T.site i j)) k.val (m i j k))

def key (b : κ) (m : Matrix b) : Pattern κ :=
  ⟨b,fun i => Quotient.mk _ (m i)⟩

def gives (b : κ) (g : G) (v : Pattern κ) :=
  Query.any (Matrix b) fun m => (obs T f b g m).both (.fact (key b m = v))

def separates (b : κ) :=
  Query.all G fun g => Query.all G fun h => Query.all (Pattern κ) fun v =>
    ((gives T f b g v).both (gives T f b h v)).neg.either
      (.fact (∃ k, T.tail k ∧ h = g*k))

variable (t : Test G Ω I κ) (u : Ω)
  (temp : T = t.toTemplate) (matchF : ∀ i k, t.bit u i k = F (f i) k)

include temp matchF

theorem obs_iff (b : κ) (g : G) (m : Matrix b) :
    (obs T f b g m).holds F ↔
      (fun i j => prefixAt b (t.bit u (g • t.site i j))) = m := by
  subst T
  simp only [obs,Query.holds_everyNat,Query.holds_all,Query.holds,atBit_iff]
  constructor
  · intro h
    funext i j k
    exact (matchF _ _).trans (h i j k)
  intro e i j k
  rw [←e]
  exact (matchF _ _).symm

theorem gives_iff (b : κ) (g : G) (v : Pattern κ) :
    (gives T f b g v).holds F ↔ t.pattern u b g = v := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨a,w⟩ := Query.holds_both.mp h
    have e := (obs_iff T f t u temp matchF ..).mp a
    subst m
    exact w
  intro h
  exact ⟨_,Query.holds_both.mpr ⟨(obs_iff T f t u temp matchF ..).mpr rfl,h⟩⟩

theorem separates_iff (b : κ) :
    (separates T f b).holds F ↔ t.separates u b := by
  subst T
  simp only [separates,Query.holds_all,Query.holds_either]
  constructor
  · intro h g z e
    exact (h g z _).resolve_left (fun l => l (Query.holds_both.mpr
      ⟨(gives_iff _ f t u rfl matchF ..).mpr e,(gives_iff _ f t u rfl matchF ..).mpr rfl⟩))
  intro h g z v
  by_cases a : t.pattern u b g = t.pattern u b z
  · exact .inr (h _ _ a)
  refine .inl fun e => a ?_
  obtain ⟨x,y⟩ := Query.holds_both.mp e
  exact ((gives_iff _ f t u rfl matchF ..).mp x).trans
    ((gives_iff _ f t u rfl matchF ..).mp y).symm


variable (co : WellOrdered κ) (po : WellOrdered (Pattern κ)) (go : WellOrdered G)

def seen (b : κ) (v : Pattern κ) :=
  Query.any G fun g => gives T f b g v

def selector (g : G) :=
  Query.any κ fun b => (Query.first co (separates T f) b).both
    (Query.any (Pattern κ) fun v => (Query.first po (seen T f b) v).both
      (Query.first go (fun h => gives T f b h v) g))

theorem seen_iff (b : κ) (v : Pattern κ) :
    (seen T f b v).holds F ↔ ∃ g, t.pattern u b g = v :=
  exists_congr fun g => gives_iff T f t u temp matchF b g v

theorem select_iff (g : G) :
    (selector T f co po go g).holds F ↔ t.selected co.take po.take go.take u = g := by
  let cut := co.take (t.separates u) (t.existsCut u)
  let has : Pattern κ → Prop := fun v => ∃ h, t.pattern u cut.val h = v
  have ex : ∃ v, has v := ⟨_,(1:G),rfl⟩
  let pat := po.take has ex
  have one := Query.first_iff co (t.existsCut u) (separates_iff T f t u temp matchF)
  have two := Query.first_iff po ex (seen_iff T f t u temp matchF cut.val)
  have three := Query.first_iff (s:=fun h => t.pattern u cut.val h = pat.val)
    go pat.property (fun h => gives_iff T f t u temp matchF cut.val h pat.val)
  constructor
  · rintro ⟨b,k⟩
    obtain ⟨e,a⟩ := Query.holds_both.mp k
    have eb : cut.val = b := (one b).mp e
    subst b
    obtain ⟨v,x⟩ := a
    obtain ⟨p,y⟩ := Query.holds_both.mp x
    have ev : pat.val = v := (two v).mp p
    subst v
    exact (three g).mp y
  intro h
  exact ⟨cut.val,Query.holds_both.mpr ⟨(one _).mpr rfl,pat.val,Query.holds_both.mpr
    ⟨(two _).mpr rfl,(three _).mpr h⟩⟩⟩

end PatternQuery
end
end DiagramForcing
#print axioms DiagramForcing.PatternQuery.select_iff
