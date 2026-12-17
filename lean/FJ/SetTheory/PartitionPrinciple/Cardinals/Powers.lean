import FJ.SetTheory.PartitionPrinciple.Cardinals.RowChoice
import FJ.SetTheory.PartitionPrinciple.Cardinals.GraphFormulas

/-! Internal function sets, their evaluation maps and change of coordinates. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I J A B f g : V} {F : V → V}

/-- The set of functions from I into A *in the material model*. -/
def functions (I A : V) := cut (power (I ⊗ A)) (Maps (el I) (el A))

theorem mem_functions : f ∈ functions I A ↔ sub f (I ⊗ A) ∧ Maps (el I) (el A) f := by
  unfold functions
  rw [mem_cut (fun b => (Expr.const I).maps (.const A) b),power_mem]

theorem fnExt (p : f ∈ functions I A) (q : g ∈ functions I A)
    (t : ∀ i, i ∈ I → ev f i = ev g i) : f = g := by
  obtain ⟨a,b⟩ := mem_functions.mp p
  obtain ⟨c,d⟩ := mem_functions.mp q
  apply Sets.ext
  intro z
  constructor
  · intro k
    obtain ⟨i,y,h,_,rfl⟩ := prod_mem.mp (a _ k)
    rw [← value b.unique k,t _ h]
    exact app d h
  intro k
  obtain ⟨i,y,h,_,rfl⟩ := prod_mem.mp (c _ k)
  rw [← value d.unique k,← t _ h]
  exact app b h

def table (I : V) (F : V → V) := image I (fun i => pair i (F i))

omit [Sets V] in
theorem mem_table (d : Fn F) {z : V} : z ∈ table I F ↔ ∃ i, i ∈ I ∧ z = pair i (F i) :=
  mem_image (fun i => i.pair (d i))

omit [Sets V] in
theorem table_edge (d : Fn F) {i y : V} : edge (table I F) i y ↔ i ∈ I ∧ y = F i := by
  refine (mem_table d).trans ?_
  constructor
  · rintro ⟨j,h,t⟩
    obtain ⟨rfl,rfl⟩ := pair_eq t
    exact ⟨h,rfl⟩
  exact fun ⟨a,b⟩ => ⟨_,a,congrArg _ b⟩

theorem table_mem (d : Fn F) (b : ∀ i, i ∈ I → F i ∈ A) : table I F ∈ functions I A := by
  refine mem_functions.mpr ⟨?_,⟨fun x => ?_,fun x y t => ?_,fun i y z t u => ?_⟩⟩
  · intro z m
    obtain ⟨i,a,rfl⟩ := (mem_table d).mp m
    exact product.mpr ⟨a,b i a⟩
  · exact ⟨fun m => ⟨_,(table_edge d).mpr ⟨m,rfl⟩⟩,fun ⟨_,m⟩ => ((table_edge d).mp m).1⟩
  · obtain ⟨h,rfl⟩ := (table_edge d).mp t
    exact b _ h
  exact ((table_edge d).mp t).2.trans ((table_edge d).mp u).2.symm

omit [Sets V] in
theorem ev_table (d : Fn F) {i : V} (b : i ∈ I) : ev (table I F) i = F i :=
  value (fun _ _ _ t u => ((table_edge d).mp t).2.trans ((table_edge d).mp u).2.symm)
    ((table_edge d).mpr ⟨b,rfl⟩)

theorem const_le (a : Inh I) (A : V) : A ≼ functions I A := by
  obtain ⟨i,h⟩ := a
  refine embed (f:=fun x => table I fun _ => x)
    (fun u => (Expr.const I).image (f:=fun s i => pair i _) (Expr.last.pair u.prev))
    (fun {x} k => table_mem (fnConst x) (fun _ _ => k)) ?_
  intro x y _ _ e
  exact (ev_table (fnConst x) h).symm.trans ((congrArg (fun g => ev g i) e).trans
    (ev_table (fnConst y) h))


theorem functions_le (dom : surjects J I) (cod : A ≼ B) :
    functions I A ≼ functions J B := by
  obtain ⟨p,_,k,u⟩ := dom
  obtain ⟨q,_,l⟩ := cod
  let T (f i : V) := ev q (ev f (ev p i))
  have d (f : V) : Fn (T f) := fun i => (Expr.const q).ev ((Expr.const f).ev (fnEv p i))
  have a : Fn (fun f => table J (T f)) := fun f =>
    (Expr.const J).image (f:=fun s i => pair i (T _ i))
      (Expr.last.pair ((Expr.const q).ev (f.prev.ev (fnEv p Expr.last))))
  refine embed a (fun {f} v => table_mem (d f) fun _ m =>
    at_val l.toMaps (at_val (mem_functions.mp v).2 (at_val k m))) ?_
  intro f g b c t
  refine fnExt b c ?_
  intro i m
  obtain ⟨j,y⟩ := u i m
  have e : T f j = T g j := (ev_table (d f) (k.src y)).symm.trans
    ((congrArg (fun z => ev z j) t).trans (ev_table (d g) (k.src y)))
  unfold T at e
  rw [value k.unique y] at e
  exact cancel l (at_val (mem_functions.mp b).2 m) (at_val (mem_functions.mp c).2 m) e

theorem Same.functions (d : I ≈ₛ J) (c : A ≈ₛ B) : functions I A ≈ₛ functions J B := by
  obtain ⟨p,a,b,t⟩ := d.bij
  obtain ⟨q,e,k,z⟩ := d.symm.bij
  exact ⟨functions_le ⟨q,e,k.toMaps,z⟩ c.fwd,functions_le ⟨p,a,b.toMaps,t⟩ c.bwd⟩

/-- The von Neumann natural numbers in a transitive (or externally
well-founded) interpretation. All natural numbers are standard. -/
def Omega (o : V) := ∃ N : Nat → V, Function.Injective N ∧
  (∀ x, x ∈ o ↔ ∃ n, x = N n) ∧
  ∀ n z, z ∈ N n ↔ ∃ i, i < n ∧ z = N i

omit [Sets V] [Base V] in
theorem Omega.inh {o : V} (h : Omega o) : Inh o := by
  obtain ⟨_,_,r,_⟩ := h
  exact ⟨_,(r _).mpr ⟨0,rfl⟩⟩

end
end Material.Cardinals
