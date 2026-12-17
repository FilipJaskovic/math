import FJ.SetTheory.PartitionPrinciple.Models.Selection.TileSelection

/-! Close the suborder under the specified finite amalgamations,
permutations and extensions covering small sets. Fullness of the global
permutation group is used before taking this suborder. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]

open CountableGround.Closure
namespace Setup
variable {spec : Stage M → Prop} {S : Setup M N spec}
namespace Suborder

variable {p q r t : S.conditions}

def combine (a : Pick S) :=
  ∀ x, saved a x → ∀ y, saved a y → ∀ z, saved a z →
    (∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w) → ∃ w, saved a w ∧ x ≤ w ∧ y ≤ w ∧ z ≤ w

def carries (a : Pick S) :=
  ∀ t, saved a t → ∀ d, saved a d →
    (∃ g : permutations N, g • t = d) → ∃ g, uses a g ∧ g • t = d

def spares (a : Pick S) :=
  ∀ t, saved a t → ∀ x, saved a x → ∀ y, saved a y → ∀ s, saved a s → ∀ r, saved a r →
    (∀ i, s.contains i ∨ r.contains i → t.contains i) →
    ∃ g, uses a g ∧ (∀ i, s.contains i ∨ r.contains i → g • i = i) ∧
      ∀ i, Tile.contains (g • t) i → (x.contains i ∨ y.contains i) → s.contains i ∨ r.contains i

def patches (a : Pick S) :=
  ∀ r, saved a r → ∀ s, saved a s → ∀ g, uses a g → ∀ h, uses a h →
    (∃ k : permutations N, (∀ i, r.contains i → k • i = g • i) ∧
      (∀ i, s.contains i → k • i = h • i)) →
    ∃ k, uses a k ∧ (∀ i, r.contains i → k • i = g • i) ∧ (∀ i, s.contains i → k • i = h • i)

def expands (a : Pick S) :=
  ∀ t, saved a t → t.Full → ∃ w, saved a w ∧ t.Along w S.D.A.E ∧ w.Full

def covers (a b : Pick S) :=
  ∀ t, saved a t → ∀ r, saved a r → ∀ (J : Type), ShortIndex M J → ∀ (v : J → N), (∀ n, a (.index (v n))) →
    ∃ w, saved b w ∧ t ≤ w ∧ w.Full ∧
      (∀ i, r.contains i → w.contains i) ∧ ∀ b n, w.contains (b,v n)

def Core (a : Pick S) :=
  combine a ∧ carries a ∧ spares a ∧ patches a ∧ expands a

def Requests (a : Pick S) :=
  combine a ∧ carries a ∧ spares a ∧ patches a ∧ expands a ∧ covers a a

theorem coverSet (S : Setup M N spec) (r : S.conditions) {J : Type 1} (s : Size M J) (v : J → N) :
    Size M {i : labels N // r.contains i ∨ ∃ b n, i = (b,v n)} := by
  refine twoSmall (inside r) ?_
  apply (Size.bool.prod s).image
    (fun z => ⟨(z.1,v z.2),z.1,z.2,rfl⟩)
  rintro ⟨_,b,n,rfl⟩
  exact ⟨(b,n),rfl⟩

theorem requests (S : Setup M N spec) : possible (Core (S:=S)) := by
  refine Can.and ?_ (Can.and ?_ (Can.and ?_ (Can.and ?_ ?_)))
  · unfold combine
    apply tiles
    intro x
    apply tiles
    intro y
    apply tiles
    intro z
    apply Can.given
    rintro ⟨w,l⟩
    exact (Can.get _).usingRule fun _ h => ⟨w,h,l⟩
  · unfold carries
    apply tiles
    intro t
    apply tiles
    intro d
    apply Can.given
    rintro ⟨g,l⟩
    exact (Can.get _).usingRule fun _ h => ⟨g,h,l⟩
  · unfold spares
    apply tiles
    intro t
    apply tiles
    intro x
    apply tiles
    intro y
    apply tiles
    intro s
    apply tiles
    intro r
    apply Can.given
    intro e
    obtain ⟨g,l⟩ := (Tile.indexSupply S.room).finite t x y s r e
    exact (Can.get _).usingRule fun _ h => ⟨g,h,l⟩
  · unfold patches
    apply tiles
    intro r
    apply tiles
    intro s
    apply groups
    intro g
    apply groups
    intro h
    apply Can.given
    rintro ⟨k,l⟩
    exact (Can.get _).usingRule fun _ b => ⟨k,b,l⟩
  · unfold expands
    apply tiles
    intro t
    apply Can.given
    intro e
    obtain ⟨w,l⟩ := Tile.next S.fill t e S.unit S.spare
    exact (Can.get _).usingRule fun _ h => ⟨w,h,l⟩

/-- One output for each small range is enough, even when that
range has many different enumerations. -/
theorem addSmall (a : Pick S) (s : Size M (Subtype a)) :
    possible (fun b => covers a b) := by
  let L := {x : N // a (.index x)}
  let D := {t : S.conditions // saved a t}
  have l : Size M L := s.via (fun x => ⟨.index x.val,x.property⟩)
    (fun _ _ e => Subtype.ext (Item.index.inj (congrArg Subtype.val e)))
  have d : Size M D := s.via (fun x => ⟨.tile x.val,x.property⟩)
    (fun _ _ e => Subtype.ext (Item.tile.inj (congrArg Subtype.val e)))
  have h : possible (S:=S) (fun b => ∀ t r : D, ∀ u : ShortPool M L,
      ∃ w, saved b w ∧ t.val ≤ w ∧ w.Full ∧
        (∀ i, r.val.contains i → w.contains i) ∧
        ∀ j (x : Subtype u.val), w.contains (j,x.val.val)) := by
    refine Can.all d (fun t => Can.all d (fun r => Can.all (l.supports (Size.same M)) (fun u => ?_)))
    obtain ⟨w,g,f,k⟩ := S.extend t.val
      (coverSet S r.val u.property.fits (fun x : Subtype u.val => x.val.val))
    exact (Can.get _).usingRule fun _ y =>
      ⟨w,y,g,f,fun _ e => k _ (.inl e),fun j n => k _ (.inr ⟨j,n,rfl⟩)⟩
  apply h.usingRule
  intro b f t ht r hr J sj v hv
  let g (j : J) : L := ⟨v j,hv j⟩
  let u : ShortPool M L := ⟨fun x => ∃ j, g j = x,
    (show ShortDomain M J from ⟨J,sj,Size.same J⟩).image (fun j => ⟨g j,j,rfl⟩)
      (by rintro ⟨_,j,rfl⟩; exact ⟨j,rfl⟩)⟩
  obtain ⟨w,e,m,k,n,y⟩ := f ⟨t,ht⟩ ⟨r,hr⟩ u
  exact ⟨w,e,m,k,n,fun j i => y j ⟨g i,i,rfl⟩⟩

/-- Iterate the ordinary closure together with the small-range
requests. Any small list of retained items is present at one stage. -/
theorem chooseFrame (S : Setup M N spec) :
    ∃ a : Pick S, Size M (Subtype a) ∧ Basic a ∧ Requests a := by
  obtain ⟨f,w⟩ := (basic S).and (requests S)
  have act (a : Pick S) : possible (fun b => closed f b ∧
      (Size M (Subtype a) → (∀ x, a x → b x) ∧ covers a b)) := by
    refine Can.and ⟨f,fun _ e => e⟩ (Can.given (fun s => Can.and ?_ (addSmall a s)))
    exact (Can.all s (Q:=fun x b => b x.val) (fun _ => Can.get _)).usingRule
      fun _ h x e => h ⟨x,e⟩
  let op (a : Pick S) := Classical.choose (act a).existsPart
  have ok (a : Pick S) := Classical.choose_spec (act a).existsPart
  let b := Collection.all (rounds M) op
  have size : Size M (Subtype b) := Collection.small (rounds M) op fun p _ => (ok p).1
  have cv (i : (rounds M).A) := (ok (Collection.previous (rounds M) op i)).2.2
    (size.less (fun _ ⟨a,k⟩ => ⟨a.val,k⟩))
  have cl : closed f b := by
    intro c k m x e
    obtain ⟨i,r⟩ := Collection.catches (rounds M) op (p:=fun y => ∃ n, c n = some y) ⟨c,fun _ h => h⟩
    apply Collection.below (rounds M) op i
    exact (ok _).2.1 c (fun n y z => (cv i).1 y (r y ⟨n,z⟩ (k n y z))) m x e
  obtain ⟨base,l,g,h,j,k⟩ := w b cl
  refine ⟨b,size,base,l,g,h,j,k,?_⟩
  intro t ht r hr J sj v hv
  let pack : Option (Option J) → Item S
    | none => .tile t
    | some none => .tile r
    | some (some i) => .index (v i)
  have tiny : ShortDomain M {x // ∃ n, pack n = x} :=
    (show ShortDomain M (Option (Option J)) from ⟨_,sj.option.option,Size.same _⟩).image (fun n => ⟨pack n,n,rfl⟩)
      (by rintro ⟨_,n,rfl⟩; exact ⟨n,rfl⟩)
  obtain ⟨i,u⟩ := Collection.catchesSmall (rounds M) op tiny
  obtain ⟨z,m,e⟩ := (cv i).2 t (u _ ⟨none,rfl⟩ ht) r (u _ ⟨some none,rfl⟩ hr)
    J sj v (fun n => u _ ⟨some (some n),rfl⟩ (hv n))
  exact ⟨z,Collection.below (rounds M) op i _ m,e⟩

end Suborder
end Setup
end
end DiagramStage.Construction
