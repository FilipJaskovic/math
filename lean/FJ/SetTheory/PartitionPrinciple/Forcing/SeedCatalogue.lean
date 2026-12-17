import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.SupportBounds

/-!
A single invariant list of partial graph names. The list and its
properties are made before forcing. Interpretation uses directedness
and the indicated dense sets only. In particular the list need not
be enlarged to take account of permutations in an extension.
-/
namespace DiagramForcing.Seed
open LiftedProbe (Order)
open DiagramSelection LocalClasses
variable {D I G W E : Type 1} [Order D] [Group G] [Action G D] [Action G I] [Action G W]

structure Catalogue (D G I W E : Type 1) [Order D] [Group G]
    [Action G D] [Action G I] [Action G W] (child : I → Prop) (symbols : W → Prop) where
  clause : E → D → I → W → Prop
  fixed : ∀ e (g : G) r i w, clause e (g • r) (g • i) (g • w) ↔ clause e r i w
  tag : ∀ {e r i w}, clause e r i w → child i
  literal : ∀ {e i r s t w w'}, clause e r i w → clause e s i w' → r ≤ t → s ≤ t → w = w'
  dense : ∀ w, symbols w → ∀ p, DenseHere p (fun r => ∃ e i, clause e r i w)

namespace Catalogue
variable {child : I → Prop} {symbols : W → Prop}
  (C : Catalogue D G I W E child symbols) (d : Cone D)
  {A Z : Type 1} (label : I → A) (look : W → Z)

def seen (w : W) := ∃ r, d.seen r ∧ ∃ e i, C.clause e r i w

def graphs (e : E) (b : A) (z : Z) :=
  ∃ r i w, d.seen r ∧ C.clause e r i w ∧ label i = b ∧ look w = z

theorem partialMaps (h : Function.Injective label) (e : E) :
    Assemble.single (C.graphs d label look e) := by
  rintro _ _ _ ⟨r,i,w,s,t,rfl,rfl⟩ ⟨r',i',w',s',t',a,rfl⟩
  obtain ⟨q,_,l,m⟩ := d.common r r' s s'
  cases h a
  exact congrArg look (C.literal t t' l m)

theorem onChildren {e b z} (v : C.graphs d label look e b z) :
    ∃ i, child i ∧ label i = b := by
  obtain ⟨_,_,_,_,t,l,_⟩ := v
  exact ⟨_,C.tag t,l⟩

theorem onto (generic : ∀ w, symbols w → C.seen d w) {Z₀ : Z → Prop}
    (names : ∀ z, Z₀ z → ∃ w, symbols w ∧ look w = z) :
    ∀ z, Z₀ z → ∃ e b, C.graphs d label look e b z := by
  intro z h
  obtain ⟨w,v,rfl⟩ := names z h
  obtain ⟨r,g,e,i,t⟩ := generic w v
  exact ⟨e,_,r,i,w,g,t,rfl,rfl⟩

end Catalogue
end DiagramForcing.Seed


namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


namespace Setup
open Seed
variable (S : Setup M N) {W : Type 1} [Action (permutations N) W] (symbols : W → Prop)

abbrev pages (W : Type 1) [Action (permutations N) W] :=
  Σ p : S.conditions, Entry (permutations N) W p

def supported :=
  ∀ w : W, symbols w → ∃ U : labels N → Prop, Size M (Subtype U) ∧
    ∀ g : permutations N, Pins U g → g • w = w


variable {symbols}
def book (s : supported (M:=M) (N:=N) symbols) :
    Catalogue S.conditions (permutations N) (labels N) W (S.pages W)
      (fun i => i.1 = false) symbols where
  clause e := e.2.put
  fixed e := e.2.fixed
  tag := by
    rintro ⟨p,e⟩ r i w ⟨g,rfl,rfl,rfl⟩
    obtain ⟨x,_,_,a⟩ := e.rootMark
    exact (g • p).typed ((Tile.moved g p _ _).mpr a)
  literal := by
    rintro ⟨p,e⟩ i r t u w w' a b k l
    exact e.literal a b k l
  dense := by
    intro w h _ t _
    obtain ⟨U,small,f⟩ := s w h
    obtain ⟨p,k,u,v⟩ := S.extend t small
    obtain ⟨j,m,_⟩ := marked u
    let e : Entry (permutations N) W p :=
      ⟨w,j,m,fun g a => f g (fun i l => a i (v i l))⟩
    exact ⟨p,k,⟨p,e⟩,j,1,Action.ident _,Action.ident _,Action.ident _⟩

end Setup
end
end DiagramStage.Construction
