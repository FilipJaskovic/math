import FJ.SetTheory.PartitionPrinciple.Cardinals.Totals

/-! Widths without cardinal representatives. A wellordered set is used
up to internal bijection. A single wellorder too large to inject into X
supplies a set of candidates for the maximum. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {I J X Y A B l m : V}
variable {Γ : Type u} {ρ : Vars V Γ} {x y z : Γ → V}

structure Width (X A : V) : Prop where
  wo : WO A
  le : A ≼ X
  bound : ∀ {U}, WO U → U ≼ X → U ≼ A

structure Copies (X B A : V) : Prop where
  wo : WO A
  le : A ⊗ B ≼ X
  bound : ∀ {U}, WO U → U ⊗ B ≼ X → U ≼ A

omit [Base V] in
theorem Expr.width (a : Expr ρ x) (b : Expr ρ y) : Formula ρ (fun s => Width (x s) (y s)) := by
  have h : Formula ρ (fun s => WO (y s) ∧ y s ≼ x s ∧
      ∀ u, WO u → u ≼ x s → u ≼ y s) :=
    .and b.wo (.and (b.le a) (.all (.imp last.wo (.imp (last.le a.prev) (last.le b.prev)))))
  exact h.change fun _ => ⟨fun t => ⟨t.1,t.2.1,fun w => t.2.2 _ w⟩,
    fun t => ⟨t.wo,t.le,fun _ w => t.bound w⟩⟩

omit [Base V] in
theorem Expr.copies (a : Expr ρ x) (b : Expr ρ y) (c : Expr ρ z) :
    Formula ρ (fun s => Copies (x s) (y s) (z s)) := by
  have h : Formula ρ (fun s => WO (z s) ∧ z s ⊗ y s ≼ x s ∧
      ∀ u, WO u → u ⊗ y s ≼ x s → u ≼ z s) :=
    .and c.wo (.and ((c.prod b).le a) (.all (.imp last.wo
      (.imp ((last.prod b.prev).le a.prev) (last.le c.prev)))))
  exact h.change fun _ => ⟨fun t => ⟨t.1,t.2.1,fun w => t.2.2 _ w⟩,
    fun t => ⟨t.wo,t.le,fun _ w => t.bound w⟩⟩

omit [Base V] in
theorem Width.move (a : Width X A) (e : X ≈ₛ Y) : Width Y A :=
  ⟨a.wo,a.le.trans e.fwd,fun w j => a.bound w (j.trans e.bwd)⟩
omit [Base V] in
theorem Copies.move (a : Copies X B A) (e : X ≈ₛ Y) : Copies Y B A :=
  ⟨a.wo,a.le.trans e.fwd,fun w j => a.bound w (j.trans e.bwd)⟩
omit [Base V] in
theorem Width.unique (a : Width X I) (b : Width X J) : I ≈ₛ J :=
  ⟨b.bound a.wo a.le,a.bound b.wo b.le⟩
omit [Base V] in
theorem Copies.unique (a : Copies X A I) (b : Copies X A J) : I ≈ₛ J :=
  ⟨b.bound a.wo a.le,a.bound b.wo b.le⟩

def seg (A l x : V) : V := cut A (fun y => ¬edge l x y)

omit [Sets V] in
theorem Expr.seg (a : Expr ρ x) (b : Expr ρ y) (c : Expr ρ z) :
    Expr ρ (fun s => Cardinals.seg (x s) (y s) (z s)) :=
  a.cut (p:=fun s v => ¬Material.edge (y s) (z s) v)
    (.neg (b.prev.edge c.prev last))

omit [Sets V] in
theorem mem_seg {i j : V} : i ∈ seg A l j ↔ i ∈ A ∧ ¬edge l j i :=
  mem_cut (p:=fun i => ¬edge l j i) fun i => .neg ((Expr.const _).edge (.const _) i)

omit [Sets V] in
theorem wo_seg (o : OrderOn A l) (i : V) : WO (seg A l i) :=
  (show WO A from ⟨l,o⟩).subset fun _ h => (mem_seg.mp h).1

open Compare in
theorem segmentMap {r : V} (o : OrderOn A l) (p : OrderOn J m)
    (t : Fixed A l J m r) (u : ¬A ≼ J) :
    ∃ v, v ∈ A ∧ Injection (el (seg A l v)) (el J) r ∧ Onto (el J) r := by
  have s := unique o p t
  have d := oneToOne o p t
  have nh : ¬∀ i, i ∈ A → ∃ z, edge r i z := by
    intro c
    have e : Injection (el A) (el J) r :=
      ⟨⟨fun x => ⟨c x,fun ⟨_,b⟩ => ((t ..).mp b).1⟩,
        fun _ _ b => ((t ..).mp b).2.1,s⟩,d⟩
    exact u e.cleaned
  have g := (covers o p t).resolve_left nh
  obtain ⟨v,k,q,e⟩ := o.find (p:=fun i => ¬∃ z, edge r i z)
    (fun i => .neg (.ex (.edge (.param _) i.prev .last)))
    (Classical.byContradiction fun w => nh fun i a => Classical.byContradiction
      (fun n => w ⟨_,a,n⟩))
  have a : ∀ x, x ∈ seg A l v ↔ ∃ y, edge r x y := by
    intro x
    rw [mem_seg]
    constructor
    · exact fun b => Classical.byContradiction fun n => b.2 (e _ b.1 n)
    rintro ⟨y,b⟩
    have w := (t ..).mp b
    refine ⟨w.1,fun k' => ?_⟩
    have ne : v ≠ x := fun h => q ⟨y,h.symm ▸ b⟩
    obtain ⟨z,_,zv⟩ := w.2.2.1 v ⟨k,ne,fun rev => ne (o.antisymm _ _ k w.1 k' rev)⟩
    exact q ⟨z,zv⟩
  have i : Injection (el (seg A l v)) (el J) r :=
    ⟨⟨a,fun _ _ b => ((t ..).mp b).2.1,s⟩,d⟩
  exact ⟨v,k,i,g⟩

theorem asSegment (o : OrderOn A l) (h : WO J) (u : ¬A ≼ J) :
    ∃ a, a ∈ A ∧ seg A l a ≈ₛ J := by
  obtain ⟨m,p⟩ := h
  obtain ⟨r,t⟩ := Compare.existsFixed A l J m
  obtain ⟨v,k,i,g⟩ := segmentMap o p t u
  obtain ⟨f,z,b⟩ := graph (seg A l v) J (p:=edge r) (fun x y => .edge (.param _) x y)
    (fun _ _ e => ⟨i.src e,i.dst e⟩)
  exact ⟨v,k,ofBij ⟨f,z,i.move (fun _ _ => (b ..).symm),
    fun y n => (g y n).imp (fun _ w => (b ..).mpr w)⟩⟩

omit [Base V] in
/-- This consequence of a seed cover replaces a Hartogs ordinal. -/
theorem large {S : V} (seed : Seed S) (X : V) : ∃ A : V, WO A ∧ ¬ A ≼ X := by
  obtain ⟨_,_,_,t,_⟩ := seed (power (X ⊗ S))
  exact ⟨_,⟨_,t.order⟩,t.large⟩

theorem widthOfBound (ac : ChoiceWO V) (o : OrderOn A l) (big : ¬A ≼ X) :
    ∃ W, Width X W := by
  let F := seg A l
  let P i := F i ≼ X
  have f : Fn F := fun v => (Expr.const _).seg (.const _) v
  have p : Pred P := fun v => (f v).le (.const _)
  let T := cut A P
  have t : WO T := (show WO A from ⟨_,o⟩).subset fun _ b => ((mem_cut p).mp b).1
  obtain ⟨r,k⟩ := t.choose ac (p:=fun i g => Injection (el (F i)) (el X) g)
    (fun v g => (f v).injects (.const _) g) (fun _ h => by
      obtain ⟨u,_,a⟩ := ((mem_cut p).mp h).2; exact ⟨u,a⟩)
  let g (z : V) := ev (ev r (left z)) (right z)
  have d : Fn g := fun z => ((Expr.const _).ev z.left).ev z.right
  refine ⟨image (total T F) g, (t.total ac f (fun i _ => wo_seg o i)).image d,
    sub_le ?_,?_⟩
  · intro _ u
    obtain ⟨_,a,rfl⟩ := (mem_image d).mp u
    obtain ⟨_,_,m,n,rfl⟩ := (mem_total f).mp a
    simp only [g,left_pair,right_pair]
    exact at_val (k _ m).toMaps n
  intro J w e
  obtain ⟨i,a,b⟩ := asSegment o w (fun j => big (j.trans e))
  have m : i ∈ T := (mem_cut p).mpr ⟨a,b.fwd.trans e⟩
  apply b.bwd.trans
  refine embed (f:=ev (ev r i)) (fun z => (Expr.const _).ev z) ?_
    (fun a b c => cancel (k _ m) a b c)
  intro x n
  exact (mem_image d).mpr ⟨_,(tag f).mpr ⟨m,n⟩,by simp [g]⟩

theorem width {S : V} (seed : Seed S) (X : V) : ∃ W, Width X W := by
  obtain ⟨A,⟨l,o⟩,n⟩ := large seed X
  exact widthOfBound seed.choiceWO o n

theorem boundProd (a : Width X A) (b : Width Y B) : Width (X ⊗ Y) (A ⊗ B) := by
  refine ⟨a.wo.prod b.wo,prodLe a.le b.le,?_⟩
  rintro W h ⟨f,_,i⟩
  let d (x : V) := left (ev f x)
  let e (x : V) := right (ev f x)
  have dl : Fn d := fun x => ((Expr.const _).ev x).left
  have dr : Fn e := fun x => ((Expr.const _).ev x).right
  have m {x : V} (g : x ∈ W) : d x ∈ X ∧ e x ∈ Y ∧ pair (d x) (e x) = ev f x := by
    obtain ⟨_,_,j,k,r⟩ := prod_mem.mp (at_val i.toMaps g)
    simp [d,e,r,j,k]
  have u : sub (image W d) X := by
    intro _ k
    obtain ⟨_,w,rfl⟩ := (mem_image dl).mp k
    exact (m w).1
  have v : sub (image W e) Y := by
    intro _ k
    obtain ⟨_,w,rfl⟩ := (mem_image dr).mp k
    exact (m w).2.1
  apply Material.embeds.trans _ (prodLe (a.bound (h.image dl) (sub_le u))
    (b.bound (h.image dr) (sub_le v)))
  exact embed (f:=fun x => pair (d x) (e x)) (fun x => (dl x).pair (dr x))
    (fun w => product.mpr ⟨(mem_image dl).mpr ⟨_,w,rfl⟩,(mem_image dr).mpr ⟨_,w,rfl⟩⟩)
    (fun j k t => cancel i j k ((m j).2.2.symm.trans (t.trans (m k).2.2)))

end
end Material.Cardinals
