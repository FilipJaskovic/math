import FJ.SetTheory.PartitionPrinciple.Cardinals.Intersections

/-! Explicit changes of indices for tagged sums. All maps here are
given by formulas. No choices indexed by the summands are needed. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y I J T B H A C M r : V} {K F G D E : V → V}

theorem reindexLe (d : Fn F) (e : Fn G) (a : Injection (el I) (el J) r)
    (u : ∀ i, i ∈ I → F i = G (ev r i)) : total I F ≼ total J G := by
  apply embed (f:=fun z => pair (ev r (left z)) (right z))
    (fun z => (fnEv r z.left).pair z.right)
  · intro _ k
    obtain ⟨i,x,m,n,rfl⟩ := (mem_total d).mp k
    rw [left_pair,right_pair]
    exact (tag e).mpr ⟨at_val a.toMaps m,(u i m) ▸ n⟩
  intro _ _ k l t
  obtain ⟨_,_,m,_,rfl⟩ := (mem_total d).mp k
  obtain ⟨_,_,n,_,rfl⟩ := (mem_total d).mp l
  simp only [left_pair,right_pair] at t
  exact pair_congr (cancel a m n (pair_eq t).1) (pair_eq t).2

theorem inverse (a : Injection (el I) (el J) r) (k : Onto (el J) r) :
    ∃ s, Injection (el J) (el I) s ∧ Onto (el I) s ∧
      ∀ y, y ∈ J → ev r (ev s y) = y := by
  obtain ⟨s,_,v⟩ := graph J I (p:=fun y x => edge r x y)
    (fun x y => .edge (.param r) y x) (fun _ _ h => ⟨a.dst h,a.src h⟩)
  have d : Injection (el J) (el I) s :=
    ⟨⟨fun y => ⟨fun m => (k _ m).imp (fun _ e => (v ..).mpr e),
      fun ⟨_,e⟩ => a.dst ((v ..).mp e)⟩,fun _ _ e => a.src ((v ..).mp e),
      fun _ _ _ e f => a.inj ((v ..).mp e) ((v ..).mp f)⟩,
      fun _ _ _ e f => a.val ((v ..).mp e) ((v ..).mp f)⟩
  exact ⟨s,d,fun _ m => ⟨_,(v ..).mpr (app a.toMaps m)⟩,
    fun _ m => value a.unique ((v ..).mp (app d.toMaps m))⟩

theorem reindex (d : Fn F) (e : Fn G) (a : Injection (el I) (el J) r)
    (k : Onto (el J) r) (u : ∀ i, i ∈ I → F i = G (ev r i)) : total I F ≈ₛ total J G := by
  obtain ⟨_,b,_,j⟩ := inverse a k
  refine ⟨reindexLe d e a u,reindexLe e d b ?_⟩
  intro i m
  rw [u _ (at_val b.toMaps m),j _ m]

theorem fnOver (d : Fn F) (e : Fn K) : Fn (fun t => total (K t) (fun i => F (pair t i))) := by
  intro Γ ρ x t
  exact (e t).total (f:=fun s i => F (pair (x s) i)) (d (t.prev.pair .last))

theorem over (d : Fn F) (e : Fn K) (T : V) :
    total (total T K) F ≈ₛ total T (fun t => total (K t) (fun i => F (pair t i))) := by
  let L t := total (K t) (fun i => F (pair t i))
  have l : Fn L := fnOver d e
  have h (t : V) : Fn (fun i => F (pair t i)) := fun i => d ((Expr.const _).pair i)
  let f (z : V) := pair (left (left z)) (pair (right (left z)) (right z))
  let g (z : V) := pair (pair (left z) (left (right z))) (right (right z))
  have a : ∀ z, z ∈ total (total T K) F → f z ∈ total T L ∧ g (f z) = z := by
    intro _ v
    obtain ⟨_,_,m,n,rfl⟩ := (mem_total d).mp v
    obtain ⟨t,_,p,q,rfl⟩ := (mem_total e).mp m
    simp only [f,g,left_pair,right_pair]
    exact ⟨(tag l).mpr ⟨p,(tag (A:=fun i => F (pair t i)) (h t)).mpr ⟨q,n⟩⟩,True.intro⟩
  have b : ∀ z, z ∈ total T L → g z ∈ total (total T K) F ∧ f (g z) = z := by
    intro _ v
    obtain ⟨t,_,m,n,rfl⟩ := (mem_total l).mp v
    obtain ⟨_,_,p,q,rfl⟩ := (mem_total (A:=fun i => F (pair t i)) (h t)).mp n
    simp only [f,g,left_pair,right_pair]
    exact ⟨(tag d).mpr ⟨(tag e).mpr ⟨m,p⟩,q⟩,True.intro⟩
  exact ⟨embed (f:=f) (fun z => z.left.left.pair (z.left.right.pair z.right))
    (fun m => (a _ m).1) (fun i j t => (a _ i).2.symm.trans ((congrArg g t).trans (a _ j).2)),
    embed (f:=g) (fun z => (z.left.pair z.right.left).pair z.right.right)
    (fun m => (b _ m).1) (fun i j t => (b _ i).2.symm.trans ((congrArg f t).trans (b _ j).2))⟩

omit [Sets V] [Base V] in
theorem tagFn (d : Fn F) (i : V) : Fn (fun z => F (pair i z)) := fun z => d ((Expr.const i).pair z)

theorem overPlus (d : Fn F) (e : Fn D) (g : Fn E)
    (a : ∀ i, i ∈ I → F (pair nil i) = D i) (b : ∀ j, j ∈ J → F (pair one j) = E j) :
    total (I ⊕ₛ J) F ≈ₛ total I D ⊕ₛ total J E := by
  let f (z : V) := pair (left (left z)) (pair (right (left z)) (right z))
  let h (z : V) := pair (pair (left z) (left (right z))) (right (right z))
  have p : ∀ z, z ∈ total (I ⊕ₛ J) F → f z ∈ total I D ⊕ₛ total J E ∧ h (f z) = z := by
    intro _ k
    obtain ⟨_,_,m,n,rfl⟩ := (mem_total d).mp k
    rcases mem_plus.mp m with ⟨_,y,rfl⟩|⟨_,y,rfl⟩
    · rw [a _ y] at n
      simp [f,h,tag e,n,y]
    rw [b _ y] at n
    simp [f,h,tag g,n,y]
  have q : ∀ z, z ∈ total I D ⊕ₛ total J E → h z ∈ total (I ⊕ₛ J) F ∧ f (h z) = z := by
    intro _ k
    rcases mem_plus.mp k with ⟨_,m,rfl⟩|⟨_,m,rfl⟩
    · obtain ⟨_,_,u,v,rfl⟩ := (mem_total e).mp m
      simp [f,h,tag d,u,v,a _ u]
    obtain ⟨_,_,u,v,rfl⟩ := (mem_total g).mp m
    simp [f,h,tag d,u,v,b _ u]
  exact ⟨embed (f:=f) (fun z => z.left.left.pair (z.left.right.pair z.right))
    (fun m => (p _ m).1) (fun i j t => (p _ i).2.symm.trans ((congrArg h t).trans (p _ j).2)),
    embed (f:=h) (fun z => (z.left.pair z.right.left).pair z.right.right)
    (fun m => (q _ m).1) (fun i j t => (q _ i).2.symm.trans ((congrArg f t).trans (q _ j).2))⟩

open Classical in
def casesOn (D E : V → V) (z : V) := if left z = nil then D (right z) else E (right z)

open Classical in
omit [Sets V] in
theorem fnCases (d : Fn D) (e : Fn E) : Fn (casesOn D E) :=
  fun z => Expr.branch (p:=fun _ => _ = nil) (z.left.eq (.const nil)) (d z.right) (e z.right)

omit [Sets V] in
@[simp] theorem casesLeft (D E : V → V) (i : V) : casesOn D E (pair nil i) = D i :=
  by simp [casesOn]
omit [Sets V] in
@[simp] theorem casesRight (D E : V → V) (i : V) : casesOn D E (pair one i) = E i :=
  by simp [casesOn,Ne.symm diff]

theorem addTotals (d : Fn D) (e : Fn E) (I J : V) :
    total (I ⊕ₛ J) (casesOn D E) ≈ₛ total I D ⊕ₛ total J E :=
  overPlus (fnCases d e) d e (fun i _ => casesLeft _ _ i) (fun i _ => casesRight _ _ i)

end
end Material.Cardinals
