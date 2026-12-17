import FJ.SetTheory.PartitionPrinciple.Forcing.Repetitions

/-! A discrete formulation of the horizontal margin. For example take
level x n to be the integer part of n times the height of x. For a fixed
missed u, any n with n ε(u) > 1 will do. This file needs just the displayed
bounds on natural numbers, in any universe in which they hold. -/
namespace DiagramForcing
open LiftedProbe (Order Join leOfEq)
open LiftedProbe.Order (trans)
open HorizontalProbe (Monoid)
open DiagramStage (System)
open DiagramStage.System (endpt root source fits)
open DiagramSelection
noncomputable section

variable {T P G I : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
open LocalClasses
open Ground (Above)
open Point
variable {kind : I → Bool} {q p t : Tile P T I kind} {K L κ : Type 1} {α β E : P}

structure Gauge (T : Type 1) [Order T] where
  level : T → Nat → Nat
  bound : ∀ t n, level t n ≤ n
  strict : ∀ u, ∃ n, ∀ x y, x ≤ y → u ≤ y → ¬u ≤ x → level x n < level y n

theorem boundedMax {X : Type 1} [Nonempty X] (f : X → Nat) (n : Nat) (h : ∀ x, f x ≤ n) :
    ∃ x, ∀ y, f y ≤ f x := by
  induction n with
  | zero => exact ⟨Classical.choice inferInstance,fun y => Nat.le_trans (h y) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases k : ∃ x, f x = n+1
    · obtain ⟨x,e⟩ := k
      exact ⟨x,fun y => e.symm ▸ h y⟩
    · exact ih (fun x => by
        have a := h x
        have w : f x ≠ n+1 := fun e => k ⟨_,e⟩
        omega)

/-- The order here is extension toward a later divisor, on the images
of a directed family. No closure of the image itself under joins is used. -/
theorem Gauge.select (M : Gauge T) {X : Type 1} [Order X] [Nonempty X]
    (pair : ∀ x y : X, ∃ z, x ≤ z ∧ y ≤ z) (π : X → T)
    (preserves : ∀ x y, x ≤ y → π x ≤ π y) :
    ∃ a : Nat → X, ∀ u, ∃ n, π u ≤ π (a n) := by
  have k := fun n => boundedMax (fun x => M.level (π x) n) n (fun x => M.bound _ n)
  let a i := Classical.choose (k i)
  refine ⟨a,fun u => ?_⟩
  obtain ⟨n,h⟩ := M.strict (π u)
  obtain ⟨y,w,l⟩ := pair (a n) u
  refine ⟨n,Classical.byContradiction fun miss => ?_⟩
  exact Nat.not_lt.mpr (Classical.choose_spec (k n) y)
    (h _ _ (preserves _ _ w) (preserves _ _ l) miss)

variable {v : Vertex (Above q)} {f g : P}

theorem Uses.directed (a : Uses v f) (b : Uses v g) : ∃ h, Uses v h ∧ f ≤ h ∧ g ≤ h := by
  obtain ⟨r,u,k⟩ := a
  obtain ⟨s,w,l⟩ := b
  obtain ⟨t,h,tr,ts⟩ := v.pair u w
  obtain ⟨j,e⟩ := (show t.val ≤ v.root.val from v.inside h)
  exact ⟨j,⟨t,h,e⟩,(k.factors e).mpr tr,(l.factors e).mpr ts⟩

theorem Uses.down (a : Uses v g) (h : f ≤ g) (u : v.root.val.level ≤ root f) :
    Uses v f := by
  obtain ⟨r,e,k⟩ := a
  have j := v.root.val.subAlong u
  have l := (j.factors k).mp h
  let s : Above q := ⟨_,trans r.over l⟩
  exact ⟨s,v.up e l j.below,j⟩

theorem Uses.under (a : Uses v f) (b : q.Along v.root.val α) : f ≤ α := by
  obtain ⟨r,_,h⟩ := a
  exact (h.factors b).mpr r.over

abbrev Used (v : Vertex (Above q)) := {f : P // Uses v f}

instance : Order (Used v) where
  le p q := p.val ≤ q.val
  rfl := Order.rfl
  trans := trans
  antisymm h k := Subtype.ext (Order.antisymm h k)

theorem givesFirst (v : Vertex (Above q)) :
    ∃ f : Used v, endpt f.val = 1 ∧ root f.val = v.root.val.level := by
  obtain ⟨p,a,b⟩ := System.idAt (P := P) v.root.val.level
  exact ⟨⟨p,v.root,v.top,Tile.unitAlong _ a b⟩,a,b⟩

theorem together (x y : Used v) : ∃ z : Used v, x ≤ z ∧ y ≤ z :=
  let ⟨d,h,x',y'⟩ := x.property.directed y.property
  ⟨⟨d,h⟩,x',y'⟩

theorem increasingList {X : Type 1} [Order X] (pair : ∀ a b : X, ∃ c, a ≤ c ∧ b ≤ c)
    (first : X) (a b : Nat → X) :
    ∃ f : Nat → X, f 0 = first ∧ (∀ i j, i ≤ j → f i ≤ f j) ∧
       ∀ n, a n ≤ f (n+1) ∧ b n ≤ f (n+1) := by
  let merge := fun x y => Classical.choose (pair x y)
  have left : ∀ x y, x ≤ merge x y := fun x y => (Classical.choose_spec (pair x y)).1
  have right : ∀ x y, y ≤ merge x y := fun x y => (Classical.choose_spec (pair x y)).2
  let f := Nat.rec (motive := fun _ => X) first (fun i p => merge p (merge (a i) (b i)))
  have step : ∀ i, f i ≤ f (i+1) := fun i => left _ _
  refine ⟨f,rfl,?_,fun n => ⟨trans (left _ _) (right _ _), trans (right _ _) (right _ _)⟩⟩
  intro i j ij
  induction ij with
  | refl => exact Order.rfl
  | step h ih => exact trans ih (step _)

structure Listing (v : Vertex (Above q)) where
  atStep : Nat → P
  ok : ∀ n, Uses v (atStep n)
  first : endpt (atStep 0) = 1
  level : root (atStep 0) = v.root.val.level
  up : ∀ i j, i ≤ j → atStep i ≤ atStep j
  covers : ∀ {f}, Uses v f → ∃ n, f ≤ atStep n

theorem listing (M : Gauge T) (v : Vertex (Above q)) : Nonempty (Listing v) := by
  obtain ⟨first,h,k⟩ := givesFirst v
  have : Nonempty (Used v) := ⟨first⟩
  obtain ⟨a,x⟩ := M.select (together (v := v)) (fun f => endpt f.val)
    (fun _ _ h => System.hor h)
  obtain ⟨b,y⟩ := M.select (together (v := v)) (fun f => root f.val)
    (fun _ _ h => System.active h)
  obtain ⟨f,l,u,t⟩ := increasingList together first a b
  refine ⟨⟨fun n => (f n).val,fun n => (f n).property,?_,?_,fun i j e => u i j e,?_⟩⟩
  · rwa [l]
  · rwa [l]
  intro g hg
  obtain ⟨i,e⟩ := x ⟨g,hg⟩
  have p : endpt g ≤ endpt (f (i+1)).val := trans e (System.hor (t i).1)
  obtain ⟨d,r,gd,fd⟩ := hg.directed (f (i+1)).property
  obtain ⟨w,m,z⟩ := System.joins ⟨_,gd,fd⟩
  obtain ⟨_,_,c⟩ := hg
  have wv := r.down (m.least gd fd) (trans c.into (System.active m.left))
  obtain ⟨j,s⟩ := y ⟨w,wv⟩
  have eq := Order.antisymm (z.least p Order.rfl) z.right
  have a' : (f (i+1)).val ≤ (f (max i j + 1)).val := u _ _ (by omega)
  have b' : (f (j+1)).val ≤ (f (max i j + 1)).val := u _ _ (by omega)
  exact ⟨max i j + 1,trans m.left (System.vertical m.right a' eq
    (trans s (System.active (trans (show (b j).val ≤ (f (j+1)).val from (t j).2) b'))))⟩

theorem Listing.flat (A : Listing v) (qfull : q.Full) (a : q.Along v.root.val α) :
    Flat v ↔ ∃ i, root (A.atStep i) = root α := by
  constructor
  · rintro ⟨s,w,h⟩
    obtain ⟨f,k,_,e⟩ := w.vertical qfull a
    obtain ⟨i,l⟩ := A.covers ⟨s,h,k⟩
    have r := Tile.fromFull qfull a
    exact ⟨i,Order.antisymm (System.active ((A.ok i).under a))
      (trans (leOfEq (r.trans e.symm)) (System.active l))⟩
  · rintro ⟨i,h⟩
    obtain ⟨s,w,f,k,b,e⟩ := Tile.existsWindowAt qfull a
    have m : f ≤ A.atStep i :=
      (System.whole b).mpr (leOfEq (e.trans ((Tile.fromFull qfull a).symm.trans h.symm)))
    have u := (A.ok i).down m k.into
    exact ⟨⟨s,w.over⟩,w,(uses_iff (s := ⟨s,w.over⟩) k).mp u⟩

theorem Listing.contractions (A : Listing v) (s : Above q) (h : v.has s) :
    ∃ i, ∀ r : Above q, r.val.Along v.root.val (A.atStep i) → r ≤ s := by
  obtain ⟨f,k⟩ := (show s.val ≤ v.root.val from v.inside h)
  obtain ⟨i,w⟩ := A.covers ⟨s,h,k⟩
  exact ⟨i,fun _ b => (k.factors b).mp w⟩

end
end DiagramForcing
#print axioms DiagramForcing.listing
#print axioms DiagramForcing.Listing.flat
