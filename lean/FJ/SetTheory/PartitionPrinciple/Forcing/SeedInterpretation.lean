import FJ.SetTheory.PartitionPrinciple.Forcing.SeedCatalogue
import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.PartialAssembly

/-! Restrict the interpretations of one invariant book of partial
graphs to the indicated target. Then spell out how the fixed diagram
in the choice proof supplies the located subsets used by assembly. -/
namespace DiagramForcing.Seed.Catalogue
open LiftedProbe (Order)
open DiagramSelection LocalClasses Assemble
variable {D I G W E : Type 1} [Order D] [Group G] [Action G D] [Action G I] [Action G W]
  {child : I → Prop} {symbols : W → Prop}
  (C : Catalogue D G I W E child symbols) (d : Cone D)
  {A Z B Y : Type 1} (label : I → A) (look : W → Z) (b : B → A) (y : Y → Z)

/-- The graph is defined from the list of interpreted graphs and two
specified inclusions. Evaluating a variable external family of names
inside the symmetric model is not required. -/
def restrict (lh : Function.Injective label) (yi : Function.Injective y)
    (s : ∀ i, child i → ∃ a, b a = label i)
    (generic : ∀ w, symbols w → C.seen d w)
    (names : ∀ k, ∃ w, symbols w ∧ look w = y k) :
    PartialCover E B Y where
  graph e a k := C.graphs d label look e (b a) (y k)
  functions e := fun h k => yi (C.partialMaps d label look lh e h k)
  covers k := by
    obtain ⟨w,v,u⟩ := names k
    obtain ⟨r,g,e,i,t⟩ := generic w v
    obtain ⟨a,m⟩ := s i (C.tag t)
    exact ⟨e,a,r,i,w,g,t,m.symm,u⟩

end DiagramForcing.Seed.Catalogue

namespace DiagramForcing.Ground
open LiftedProbe (Order)
open DiagramSelection LocalClasses Assemble

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q p : D} {F : I → κ → Bool} {d : Cone (Above q)}
  {a : Marked J κ} {E B A : Type 1} (label : I → A) (incl : B → A)

def candidates (J : Ground D I G) (q : D) (i : {x // J.has q x}) (b : B) :=
  label i.val = incl b

theorem candidatesSingle (h : Function.Injective incl) :
    single (candidates label incl J q) := fun a b => h (a.symm.trans b)

def offered (J : Ground D I G) (q : D) (x : E → B → Prop) :=
  ∀ e, ∃ i b, candidates label incl J q i b ∧ x e b

theorem locates (family : E → Table J κ) {x : E → B → Prop}
    (names : ∀ e i, value F d (family e) i → ∃ b, label i = incl b ∧ x e b)
    (lands : ∀ e, found F d (Hit J q (family e))) :
    offered label incl J q x := by
  intro e
  obtain ⟨r,s,t,h,k,i,y,u⟩ := lands e
  obtain ⟨b,l,v⟩ := names e i ⟨r,s,t,h,k,u⟩
  exact ⟨⟨i,y⟩,b,l,v⟩

theorem offered.located (x : E → B → Prop)
    (h : Function.Injective incl) (o : offered label incl J q x)
    (w : WellOrdered {i // J.has q i}) :
    ∃ (L : Type 1) (_ : WellOrdered L) (r : L → B → Prop),
      single r ∧ ∀ e, ∃ l b, r l b ∧ x e b :=
  ⟨_,w,candidates label incl J q,candidatesSingle (J:=J) (q:=q) label incl h,o⟩


theorem holdsAll {K : Type 1} {full : D → Prop} (family : E → Table J κ)
    (wide : J.Wide κ full) (large : DiagramForcing.Ample κ K)
    (root : p ≤ q) (copies : Repeats J K p q full) (l : q ≤ a.dia)
    (supp : ∀ e, Supports p (family e))
    (inhabited : ∀ e, DenseHere a (fun t => ∃ i, (family e i).holds t))
    (start : d.seen ⟨a.dia,l⟩) (live : a.Live F)
    (meets : ∀ e, Meets F d (Hit J q (family e))) :
    ∀ e, found F d (Hit J q (family e)) := by
  intro e
  have dense := uniformMeet wide large root copies l (supp e) (inhabited e)
  exact meets e ⟨_,start,_,rfl,live,dense⟩

theorem wellorderGround (E : Type 1) : Nonempty (WellOrdered E) := by
  open DiagramStage.Construction.Zermelo in
    exact ⟨{
      le := fun i j => ¬earlier j i
      antisymm := fun {i j} a b => ((line i j).resolve_left b).resolve_right a
      least := by
        intro P h
        obtain ⟨i,v,k⟩ := first P h
        exact ⟨i,v,fun j p w => k j w p⟩
    }⟩

end DiagramForcing.Ground

#print axioms DiagramForcing.Seed.Catalogue.restrict
#print axioms DiagramForcing.Ground.holdsAll
#print axioms DiagramForcing.Ground.locates
