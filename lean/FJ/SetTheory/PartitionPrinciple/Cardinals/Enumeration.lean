import FJ.SetTheory.PartitionPrinciple.Cardinals.RowOrders

/-! Specify the increasing enumeration of every wellordered row by an
initial segment of one common wellorder. The fixed point for comparing
orders is unique on the product, so the construction needs no choice of
row enumerations. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


open Compare
variable {A J l m r t : V}
variable {Γ : Type u} {ρ : Vars V Γ} {a b x y z w v : Γ → V}

omit [Base V] [Sets V] in
theorem Expr.before (h : Expr ρ a) (k : Expr ρ b) (i : Expr ρ x) (j : Expr ρ y) :
    Formula ρ (fun s => Compare.before (a s) (b s) (x s) (y s)) :=
  .and (i.mem h) (.and (.neg (i.eq j)) (.neg (k.edge j i)))

omit [Base V] [Sets V] in
theorem Expr.fixed (h : Expr ρ a) (k : Expr ρ b) (d : Expr ρ x) (o : Expr ρ y)
    (e : Expr ρ z) :
    Formula ρ (fun s => Fixed (a s) (b s) (x s) (y s) (z s)) :=
  .all (.all (.iff (e.prev.prev.edge last.prev last)
    (.and (last.prev.mem h.prev.prev) (.and (last.mem d.prev.prev) (.and
      (.all (.imp (h.prev.prev.prev.before k.prev.prev.prev last last.prev.prev)
        (.ex (.and (d.prev.prev.prev.prev.before o.prev.prev.prev.prev last last.prev.prev)
          (e.prev.prev.prev.prev.edge last.prev last)))))
      (.all (.imp (d.prev.prev.prev.before o.prev.prev.prev last last.prev)
        (.ex (.and (h.prev.prev.prev.prev.before k.prev.prev.prev.prev last last.prev.prev.prev)
          (e.prev.prev.prev.prev.edge last last.prev))))))))))

theorem contained (o : OrderOn A l) (k : Fixed A l J m r) (w : Fixed A l J m t) :
    ∀ i j, edge r i j → edge t i j := by
  have h : ∀ i, i ∈ A → ∀ j, edge r i j → edge t i j := by
    apply inductionOn (P:=fun i => ∀ j, edge r i j → edge t i j) o
      (fun i => .all (.imp ((Expr.const r).edge i.prev .last)
        ((Expr.const t).edge i.prev .last)))
    intro i _ ih j u
    obtain ⟨c,d,a,b⟩ := (k ..).mp u
    refine (w ..).mpr ⟨c,d,?_,?_⟩
    · intro v f
      obtain ⟨z,e,p⟩ := a _ f
      exact ⟨z,e,ih v (mem_seg.mpr ⟨f.1,f.2.2⟩) _ p⟩
    intro v f
    obtain ⟨z,e,p⟩ := b _ f
    exact ⟨z,e,ih z (mem_seg.mpr ⟨e.1,e.2.2⟩) _ p⟩
  exact fun _ _ p => h _ ((k ..).mp p).1 _ p

def matching (A l J m : V) := cut (A ⊗ J)
  (fun z => ∃ r, Fixed A l J m r ∧ edge r (left z) (right z))

theorem Expr.matching (h : Expr ρ a) (k : Expr ρ b) (d : Expr ρ x) (o : Expr ρ y) :
    Expr ρ (fun s => Cardinals.matching (a s) (b s) (x s) (y s)) :=
  (h.prod d).cut (p:=fun s z => ∃ r, Fixed (a s) (b s) (x s) (y s) r ∧
    Material.edge r (Cardinals.left z) (Cardinals.right z)) (.ex (.and
      (h.prev.prev.fixed k.prev.prev d.prev.prev o.prev.prev last)
      (last.edge last.prev.left last.prev.right)))

theorem matched (o : OrderOn A l) (J m : V) : Fixed A l J m (matching A l J m) := by
  obtain ⟨r,b⟩ := existsFixed A l J m
  have h (i j : V) : edge (matching A l J m) i j ↔ edge r i j := by
    unfold edge matching
    rw [mem_cut (p:=fun z => ∃ r, Fixed A l J m r ∧ edge r (left z) (right z))
      (fun z => .ex (.and ((Expr.const A).fixed (.const l) (.const J) (.const m) .last)
        (Expr.last.edge z.prev.left z.prev.right))),product,left_pair,right_pair]
    exact ⟨fun ⟨_,_,w,a⟩ => contained o w b _ _ a,
      fun a => ⟨⟨((b ..).mp a).1,((b ..).mp a).2.1⟩,r,b,a⟩⟩
  exact fun i j => (h i j).trans ((b i j).trans
    ⟨mono (fun _ _ => (h ..).mpr),mono (fun _ _ => (h ..).mp)⟩)

variable {I : V} {F G : V → V}

def Enumerates (I : V) (F : V → V) (A l : V) (P G : V → V) :=
  ∀ i, i ∈ I → P i ∈ A ∧ Injection (el (seg A l (P i))) (el (F i)) (G i) ∧
    Onto (el (F i)) (G i)

theorem RowOrders.enumerate (d : Fn F) (p : RowOrders I F r) (o : OrderOn A l)
    (u : ¬ A ≼ un (image I F)) :
    ∃ P G, Fn P ∧ Fn G ∧ Enumerates I F A l P G := by
  let G i := matching A l (F i) (ev r i)
  have g : Fn G := fun i => (Expr.const A).matching (.const l) (d i) (fnEv r i)
  let R i a := ¬∃ y, edge (G i) a y
  have q : Pred₂ R := fun i a => .neg (.ex ((g i.prev).edge a.prev .last))
  refine ⟨_,G,fnLeast o q,g,?_⟩
  intro i m
  have small : ¬A ≼ F i := fun b => u (b.trans (sub_le (fun _ t =>
    mem_un.mpr ⟨_,(mem_image d).mpr ⟨i,m,rfl⟩,t⟩)))
  obtain ⟨v,a,k,b⟩ := segmentMap o (p.2 _ m).2 (matched o _ _) small
  have t : first A l (R i) v := by
    refine ⟨a,fun h => (mem_seg.mp ((k.defined v).mpr h)).2 (orderRefl o a),?_⟩
    exact fun y z w => Classical.byContradiction fun h =>
      w ((k.defined y).mp (mem_seg.mpr ⟨z,h⟩))
  rw [show least A l R i = v from pick_unique t (fun _ c => o.one c t)]
  exact ⟨a,k,b⟩

omit [Base V] in
theorem ontoSize {X Y : V} (k : Injection (el X) (el Y) r) (b : Onto (el Y) r) :
    X ≈ₛ Y := by
  obtain ⟨f,z,t⟩ := graph X Y (p:=edge r) (fun x y => .edge (.param _) x y)
    (fun _ _ e => ⟨k.src e,k.dst e⟩)
  exact ofBij ⟨f,z,k.move (fun _ _ => (t ..).symm),
    fun y n => (b y n).imp (fun _ w => (t ..).mpr w)⟩

def reverseAt (r y : V) := pick (fun x => edge r x y ∧ ∀ z, edge r z y → z = x)

omit [Sets V] in
theorem Expr.reverseAt (a : Expr ρ x) (b : Expr ρ y) :
    Expr ρ (fun s => Cardinals.reverseAt (x s) (y s)) :=
  Expr.pick (p:=fun s v => Material.edge (x s) v (y s) ∧
    ∀ z, Material.edge (x s) z (y s) → z = v)
    (.and (a.prev.edge last b.prev)
      (.all (.imp (a.prev.prev.edge last b.prev.prev) (last.eq last.prev))))
    (fun _ _ _ k h => h.2 _ k.1)

omit [Sets V] in
theorem back {X Y y : V} (k : Injection (el X) (el Y) r) (b : Onto (el Y) r)
    (m : y ∈ Y) : reverseAt r y ∈ X ∧ edge r (reverseAt r y) y := by
  obtain ⟨x,n⟩ := b _ m
  have e : reverseAt r y = x := pick_unique ⟨n,fun _ w => k.inj w n⟩ (fun _ w => k.inj w.1 n)
  rw [e]
  exact ⟨k.src n,n⟩

end
end Material.Cardinals
