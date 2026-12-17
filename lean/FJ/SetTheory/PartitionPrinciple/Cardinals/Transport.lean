import FJ.SetTheory.PartitionPrinciple.Cardinals.Seed
import FJ.SetTheory.PartitionPrinciple.Cardinals.PowerBounds
import FJ.SetTheory.PartitionPrinciple.Cardinals.Classification

/-! Transport the separating partition, its fibre bound and all the
classification results to an equipotent carrier, as in §17. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {X Y A B H W K o T r : V} {F G : V → V}

theorem rowEquiv (d : Fn F) (g : Fn G) (b : Injection (el X) (el Y) r)
    (c : Onto (el Y) r) (e : ∀ x, x ∈ X → F x = G (ev r x)) (i : V) :
    row X F i ≈ₛ row Y G i := by
  have m (x : V) (v : x ∈ X) : ev r x ∈ row Y G i ↔ x ∈ row X F i := by
    rw [mem_row g,mem_row d,e _ v]
    exact ⟨fun h => ⟨v,h.2⟩,fun h => ⟨at_val b.toMaps v,h.2⟩⟩
  obtain ⟨j,u,k,t⟩ := into (A:=row X F i) (B:=row Y G i) (fnEv r)
    (fun a => (m _ ((mem_row d).mp a).1).mpr a)
  apply ofBij
  refine ⟨j,u,⟨k,?_⟩,?_⟩
  · intro _ _ _ v w
    exact cancel b ((mem_row d).mp (k.src v)).1 ((mem_row d).mp (k.src w)).1
      (((t ..).mp v).2.symm.trans ((t ..).mp w).2)
  intro y v
  obtain ⟨x,l⟩ := c _ ((mem_row g).mp v).1
  have q := value b.unique l
  exact ⟨_,(t ..).mpr ⟨(m x (b.src l)).mp (q.symm ▸ v),q.symm⟩⟩

theorem movePartition (p : BadPartition B H) (j : X ≈ₛ B) : BadPartition X H := by
  obtain ⟨f,_,k,c⟩ := j.bij
  obtain ⟨r,a,g,l⟩ := BadProjection p
  let F x := ev r (ev f x)
  have d : Fn F := fun x => fnEv r (fnEv f x)
  obtain ⟨s,b,t,u⟩ := into (A:=X) (B:=H) d
    (fun m => at_val a (at_val k.toMaps m))
  refine ⟨p.1,⟨s,b,t,?_,?_⟩,fun v => p.2.2 (j.bwd.trans v)⟩
  · intro i h
    obtain ⟨y,m⟩ := g _ h
    obtain ⟨x,z⟩ := c _ (a.src m)
    exact ⟨x,(u ..).mpr ⟨k.src z,by simp only [F,value k.unique z,value a.unique m]⟩⟩
  intro i h
  refine ⟨row X F i,fun z => ?_,((rowEquiv d (fnEv r) k c (fun _ _ => rfl) i).trans
    (l i h)).bij⟩
  rw [mem_row d,u,eq_comm (a:=i)]

theorem Basis.transport (t : Basis B H) (j : X ≈ₛ B) : Basis X H := by
  refine ⟨moveSeed t.seed j,t.pp,movePartition t.partition j,
    (j.prod j).fwd.trans (t.square.trans j.bwd),?_⟩
  intro D m
  obtain ⟨A,s,e⟩ := asSubset ((sub_le m).trans j.fwd)
  rcases t.classify A s with o|u|v
  · exact .inl (o.down e.fwd)
  · exact .inr (.inl (e.trans u))
  exact .inr (.inr (e.trans (v.trans j.symm)))

theorem transportFibre (a : LargeFibre B H) (j : X ≈ₛ B) : LargeFibre X H := by
  obtain ⟨f,_,k,c⟩ := j.symm.bij
  intro F d u
  let G b := F (ev f b)
  have g : Fn G := fun b => d (fnEv f b)
  obtain ⟨i,l,z⟩ := a G g (fun _ m => u _ (at_val k.toMaps m))
  exact ⟨_,l,z.trans (rowEquiv g d k c (fun _ _ => rfl) i).fwd⟩

/-- The common conclusion of Theorems A and B on a specified power set. -/
structure OnPower (K H W o : V) : Prop where
  subset : sub H (power K)
  naturals : Omega o
  countable : functions o H ≈ₛ H
  partition : BadPartition (power K) H
  gap : ∀ I, WO I → ¬power K ≼ I ⊗ H
  classification : Classification (power K) H W

theorem transportToPower (t : Basis B H) (l : LargeFibre B H)
    (c : Width H W) (h : PowerLaws B H K) (w : Width (power K) T) (v : T ≼ B)
    (u : Omega o) (p : functions o H ≈ₛ H) : OnPower K H W o := by
  have j := (h.criterion T w).mpr v
  have s := t.transport j
  exact ⟨h.parents,u,p,s.partition,fun _ => s.gap,classify s (transportFibre l j) c⟩

/-- The width bound suffices for the full conclusion on the power set.
It is necessary as well, since the classification pins down its width. -/
theorem transportCriterion (t : Basis B H) (l : LargeFibre B H)
    (c : Width H W) (h : PowerLaws B H K) (w : Width (power K) T)
    (u : Omega o) (p : functions o H ≈ₛ H) : OnPower K H W o ↔ T ≼ W :=
  ⟨fun a => a.classification.children.bound w.wo w.le,
    fun v => transportToPower t l c h w (v.trans (t.widthB c).le) u p⟩

end
end Material.Cardinals
