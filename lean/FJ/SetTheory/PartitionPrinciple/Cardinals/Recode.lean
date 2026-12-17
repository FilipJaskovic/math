import FJ.SetTheory.PartitionPrinciple.Cardinals.Transport
import FJ.SetTheory.PartitionPrinciple.Cardinals.FirstUncountable

/-! Pass from an arbitrary enumeration of a ground cardinal to its
von Neumann ordinal. Both the domain and the parent set have to move.
The conjugating maps are internal graphs. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

variable {B H Y W K T o A : V}

theorem renameRange (s : BadPartition B H) (t : H ≈ₛ Y) : BadPartition B Y := by
  obtain ⟨j,_,k,l⟩ := t.bij
  obtain ⟨r,a,c,d⟩ := BadProjection s
  let F x := ev j (ev r x)
  have D : Fn F := fun x => fnEv j (fnEv r x)
  obtain ⟨f,b,w,e⟩ := into (A:=B) (B:=Y) D
    (fun n => at_val k.toMaps (at_val a n))
  have q := (t.symm.prod t.symm).trans ((ofBij s.1).trans t)
  refine ⟨q.bij,⟨f,b,w,?_,?_⟩,fun z => s.2.2 (z.trans (t.symm.prod t.symm).fwd)⟩
  · intro y v
    obtain ⟨i,u⟩ := l _ v
    obtain ⟨x,z⟩ := c _ (k.src u)
    exact ⟨x,(e ..).mpr ⟨a.src z,by simp only [F,value a.unique z,value k.unique u]⟩⟩
  intro y v
  obtain ⟨i,u⟩ := l _ v
  refine ⟨row B (ev r) i,?_,((d _ (k.src u)).trans t).bij⟩
  intro x
  rw [mem_row (fnEv r),e]
  constructor
  · rintro ⟨g,z⟩
    exact ⟨g,by simp only [F,z,value k.unique u]⟩
  rintro ⟨g,z⟩
  exact ⟨g,cancel k (at_val a g) (k.src u) (z.symm.trans (value k.unique u).symm)⟩

theorem Basis.rename (b : Basis B H) (t : H ≈ₛ Y) : Basis B Y := by
  refine ⟨b.seed,b.pp,renameRange b.partition t,b.square,?_⟩
  intro Z u
  exact (b.classify _ u).imp_right (fun z => z.imp_left (fun r => r.trans t))

theorem LargeFibre.rename (a : LargeFibre B H) (t : H ≈ₛ Y) : LargeFibre B Y := by
  obtain ⟨j,_,k,onto⟩ := t.symm.bij
  intro F d v
  let G x := ev j (F x)
  have D : Fn G := fun x => fnEv j (d x)
  obtain ⟨i,b,c⟩ := a G D (fun _ w => at_val k.toMaps (v _ w))
  obtain ⟨i',g⟩ := onto i b
  refine ⟨i',k.src g,t.bwd.trans (c.trans (sub_le ?_))⟩
  intro x m
  obtain ⟨l,z⟩ := (mem_row D).mp m
  exact (mem_row d).mpr ⟨l,cancel k (v _ l) (k.src g) (z.trans (value k.unique g).symm)⟩

theorem realizeOnPower (b : Basis B H) (l : LargeFibre B H) (w : Width H W)
    (h : B ≼ power K) (u : Width (power K) T) (r : T ≼ W)
    (q : Omega o) (c : functions o H ≈ₛ H) : ∃ Y, OnPower K Y W o := by
  obtain ⟨Y,d,t⟩ := asSubset (b.hb.trans h)
  have z := (fullPower b h u).mpr (r.trans (w.le.trans b.hb))
  have k := (b.transport z).rename t
  exact ⟨Y,d,q,((Same.refl o).functions t.symm).trans (c.trans t),k.partition,
    fun _ => k.gap,classify k ((transportFibre l z).rename t) (w.move t)⟩

theorem recodePower (b : Basis B H) (l : LargeFibre B H) (w : Width H W)
    (h : PowerLaws B H A) (u : Width (power A) T) (r : T ≼ W)
    (q : FirstUncountable o K) (c : functions o H ≈ₛ H) (k : A ≈ₛ K) :
    ∃ Y, OnPower K Y W o :=
  realizeOnPower b l w ((sub_le h.children).trans (powerLe k.fwd))
    (u.move ⟨powerLe k.fwd,powerLe k.bwd⟩) r q.naturals c

end
end Material.Cardinals
