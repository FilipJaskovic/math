import FJ.SetTheory.PartitionPrinciple.Cardinals.OrderCodes
import FJ.SetTheory.PartitionPrinciple.Cardinals.Multiplication

/-! A uniformly definable operation increasing the width. Iterate
it along any internal wellorder to get strictly increasing
wellordered cardinalities. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {I l X Y A B W : V} {F G : V → V}

theorem largerInside (s : Seed B) (X : V) :
    ∃ D, WO D ∧ ¬D ≼ X ∧ D ≼ power (X ⊗ X) := by
  obtain ⟨_,⟨l,o⟩,n⟩ := large s X
  obtain ⟨D,v,h,k⟩ := leastFailure (P:=fun t => ¬t ≼ X) o
    (fun t => .neg (t.le (.const X))) n
  have w : WO D := ⟨l,v⟩
  let P i f := Injection (el (seg D l i)) (el X) f
  have p : Pred₂ P := fun i f => ((Expr.const D).seg (.const l) i).injects (.const X) f
  have a (i : V) (m : i ∈ D) : ∃ f, P i f := by
    obtain ⟨_,_,b⟩ := Classical.byContradiction (k i m)
    exact ⟨_,b⟩
  obtain ⟨g,q⟩ := w.choose s.choiceWO p a
  let C i := orderCode (seg D l i) l (ev g i)
  have c : Fn C := fun i => ((Expr.const D).seg (.const l) i).orderCode (.const l) (fnEv g i)
  refine ⟨D,w,h,embed c (fun u => codeBound (q _ u) l) ?_⟩
  intro i j u r e
  apply Classical.byContradiction
  intro b
  rcases earlierEither v u r b with y|y
  · exact noDescent v r y (q _ u) (q _ r) e
  exact noDescent v u y (q _ r) (q _ u) e.symm

omit [Sets V] in
theorem sameImage (a : Fn F) (b : Fn G) (h : ∀ i, i ∈ I → F i = G i) :
    image I F = image I G := by
  apply Base.zf.ext
  intro z
  rw [mem_image a,mem_image b]
  exact ⟨fun ⟨i,k,q⟩ => ⟨i,k,q.trans (h _ k)⟩,fun ⟨i,k,q⟩ => ⟨i,k,q.trans (h _ k).symm⟩⟩

def nextWidth (I l W i g : V) := join W
  (un (image (seg I l i) (fun x => power (ev g x ⊗ ev g x))))

theorem stages (o : OrderOn I l) (W : V) :
    ∃ g, (∀ i, i ∈ I → sub W (ev g i)) ∧
      ∀ i j, i ∈ I → j ∈ seg I l i → sub (power (ev g j ⊗ ev g j)) (ev g i) := by
  let F (g x : V) := power (ev g x ⊗ ev g x)
  have d (g : V) : Fn (F g) := fun x => ((fnEv g x).prod (fnEv g x)).power
  have h : Fn₂ (nextWidth I l W) := by
    intro Γ ρ x y i g
    exact (Expr.const W).join ((((Expr.const I).seg (.const l) i).image
      (f:=fun s => F (y s)) (((g.prev.ev .last).prod (g.prev.ev .last)).power)).un)
  have e : LocalStep I l (nextWidth I l W) := by
    intro i _ f g k
    have z := sameImage (I:=seg I l i) (d f) (d g) (fun j a => by simp [F,k _ a])
    exact congrArg (fun u => join W (un u)) z
  obtain ⟨g,_,v⟩ := recursion o h e
  refine ⟨g,?_,?_⟩
  · intro i m x u
    rw [v i m]
    exact mem_join.mpr (.inl u)
  intro i j a b x q
  rw [v _ a]
  exact mem_join.mpr (.inr (mem_un.mpr ⟨_,(mem_image (d g)).mpr ⟨j,b,rfl⟩,q⟩))

theorem grow (s : Seed B) (o : OrderOn I l) (u : WO W) :
    ∃ g, (∀ i, i ∈ I → WO (ev g i) ∧ W ≼ ev g i) ∧
      ∀ i j, i ∈ I → j ∈ seg I l i →
        ev g j ≼ ev g i ∧ ¬ev g i ≼ ev g j := by
  obtain ⟨r,a,b⟩ := stages o W
  have w : WO I := ⟨_,o⟩
  obtain ⟨g,k⟩ := w.choose s.choiceWO (p:=fun i v => Width (ev r i) v)
    (fun i v => (fnEv r i).width v) (fun i _ => width s _)
  refine ⟨g,fun i m => ⟨(k i m).wo,(k _ m).bound u (sub_le (a i m))⟩,?_⟩
  intro i j m n
  have q := k j (mem_seg.mp n).1
  obtain ⟨D,d,h,v⟩ := largerInside s (ev r j)
  have p := (k i m).bound d (v.trans (sub_le (b _ _ m n)))
  have z : ¬ev g i ≼ ev g j := fun f => h (p.trans (f.trans q.le))
  exact ⟨(q.wo.compare (k i m).wo).resolve_right z,z⟩

end
end Material.Cardinals
