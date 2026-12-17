import FJ.SetTheory.PartitionPrinciple.Models.Wide.LongChain

/-! A vertex whose positive occurrences are open can be decided on
a stronger condition. First force its countable cofinal spine, then
exclude unbounded growth by the chain lemma. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K


variable {D : Type 1} [Order D]

namespace Basis
variable (B : Basis G I K)
  (spine : ∀ v : Vertex D, Spine v)
  (P : B.Trial → D → Prop)

def matchesAt (x : B.Trial) (v : Vertex D) := ∀ s, P x s ↔ v.has s

include spine

theorem lowerCone (r : D) (c : B.Below)
    (o : ∀ x : B.Trial, c.val.Read x.val → ∀ s, P x s →
      ∃ d : Bits I K, d.Read x.val ∧ B.onAll d (fun y => P y s))
    (a : ∀ x : B.Trial, c.val.Read x.val →
      ∃ v : Vertex D, v.root = r ∧ B.matchesAt P x v)
    {x : B.Trial} (w : c.val.Read x.val) (v : Vertex D)
    (b : B.matchesAt P x v) (u : v.root = r) :
    ∃ d, c.val.Extends d ∧ d.Read x.val ∧ B.onAll d (fun y => ∀ s, v.has s → P y s) := by
  let l := spine v
  have h (n) := o x w _ ((b _).mpr (l.here n).covers)
  let t (n) := Classical.choose (h n)
  have y (n) : (t n).Read x.val := (Classical.choose_spec (h n)).1
  let f : Bits I K := {
    bit i j z := ∃ n, (t n).bit i j z
    clear := by
      rintro i j a b ⟨n,p⟩ ⟨m,g⟩
      exact (y n _ _ _ p).symm.trans (y m _ _ _ g)
    thin := Bits.unionSmall (ShortDomain.ofCount (Size.same Nat)) t }
  have m : f.Read x.val := by rintro _ _ _ ⟨n,p⟩; exact y n _ _ _ p
  obtain ⟨d,e,j,g⟩ := Bits.addTo w m
  refine ⟨d,e,g,fun z p s l' => ?_⟩
  obtain ⟨k,y',t'⟩ := a z (e.readBelow p)
  obtain ⟨n,v'⟩ := l.covers s l'
  have i : (t n).Read z.val := fun _ _ _ l => j.readBelow p _ _ _ ⟨n,l⟩
  have l'' := (Classical.choose_spec (h n)).2 z i
  exact (t' _).mpr (k.up ((t' _).mp l'') v' (by rw [y',← u]; exact v.inside l'))

theorem decideVertex (r : D) (c : B.Below)
    (o : ∀ x : B.Trial, c.val.Read x.val → ∀ s, P x s →
      ∃ d : Bits I K, d.Read x.val ∧ B.onAll d (fun y => P y s))
    (a : ∀ x : B.Trial, c.val.Read x.val →
      ∃ v : Vertex D, v.root = r ∧ B.matchesAt P x v) :
    ∃ d, ∃ v : Vertex D, c.val.Extends d ∧ v.root = r ∧ B.onAll d (fun x => B.matchesAt P x v) := by
  apply Classical.byContradiction
  intro no
  let Step := {z : Bits I K × Vertex D × Bits I K // c.val.Extends z.1 ∧ z.2.1.root = r ∧
    z.2.2.Extends z.1 ∧ (∃ x : B.Trial, z.2.2.Read x.val ∧ B.matchesAt P x z.2.1) ∧
    B.onAll z.1 (fun y => ∀ s, z.2.1.has s → P y s) ∧
    ∃ s, ¬z.2.1.has s ∧ B.onAll z.1 (fun y => P y s)}
  have next (d : Bits I K) (e : c.val.Extends d) : ∃ z : Step, d.Extends z.val.2.2 := by
    obtain ⟨x,m⟩ := B.hasTrial (c.property.next e)
    obtain ⟨v,u,b⟩ := a _ (e.readBelow m)
    obtain ⟨d₁,_,l,t⟩ := B.lowerCone spine P r c o a (e.readBelow m) v b u
    obtain ⟨d₂,g,g',_⟩ := Bits.addTo m l
    have ex : ∃ y : B.Trial, d₂.Read y.val ∧ ∃ s, P y s ∧ ¬v.has s := by
      apply Classical.byContradiction
      intro j
      refine no ⟨d₂,v,e.next g,u,fun y h s => ⟨fun p => ?_,t y (g'.readBelow h) s⟩⟩
      exact Classical.byContradiction fun n => j ⟨y,h,s,p,n⟩
    obtain ⟨y,p,s,i,k⟩ := ex
    obtain ⟨d₃,l',t'⟩ := o y ((e.next g).readBelow p) s i
    obtain ⟨d₄,j,j',_⟩ := Bits.addTo p l'
    exact ⟨⟨(d₄,v,d),e.next (g.next j),u,g.next j,⟨x,m,b⟩,fun y h => t y ((g'.next j).readBelow h),
      s,k,fun y h => t' y (j'.readBelow h)⟩,Bits.Extends.self _⟩
  obtain ⟨f,l⟩ := Bits.iterate c.val (fun z : Step => z.val.2.2) (fun z => z.val.1)
    (fun z => z.property.2.2.1) (fun z => z.property.1) next
  let v (i) := (f i).val.2.1
  have up (i j : K) (h : i ≤ j) (s) (y : (v i).has s) : (v j).has s := by
    by_cases b : i = j
    · exact b ▸ y
    obtain ⟨x,t,u⟩ := (f j).property.2.2.2.1
    exact (u s).mp ((f i).property.2.2.2.2.1 x ((l i j ⟨h,b⟩).readBelow t) s y)
  obtain ⟨i,b⟩ := vertexStop spine r v (fun i => (f i).property.2.1) up
  obtain ⟨s,a',h⟩ := (f i).property.2.2.2.2.2
  let j := ArraySize.calendar.succ i
  obtain ⟨x,t,u⟩ := (f j).property.2.2.2.1
  exact a' (b j s ((u s).mp (h x ((l i j (ArraySize.calendar.grows i)).readBelow t))))

end Basis

end
end DiagramForcing
