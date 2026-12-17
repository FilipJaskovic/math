import FJ.SetTheory.PartitionPrinciple.Cardinals.Width

/-! Restricting an injection to its occupied rows. In particular,
replacing equipotent summands preserves the first coordinate. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B C D I J U W X Y f : V} {F G : V → V}

omit [Sets V] in
theorem fnEv (f : V) : Fn (ev f) := fun x => (Expr.const f).ev x

omit [Base V] [Sets V] in
theorem fnConst (a : V) : Fn (fun _ : V => a) := fun _ => .const a

omit [Sets V] in
theorem retarget {p q r : V → Prop} (i : Injection p q f)
    (h : ∀ x, p x → r (ev f x)) : Injection p r f := by
  refine ⟨⟨i.defined,?_,i.unique⟩,i.separates⟩
  intro x y e
  rw [← value i.unique e]
  exact h x (i.src e)

omit [Sets V] in
theorem subImage (d : Fn F) (h : ∀ x, x ∈ A → F x ∈ B) : sub (image A F) B := by
  intro _ k
  obtain ⟨_,m,rfl⟩ := (mem_image d).mp k
  exact h _ m

theorem imageSubset (d : Fn F) (h : ∀ x, x ∈ A → F x ∈ B)
    (k : ∀ x y, x ∈ A → y ∈ A → F x = F y → x = y) :
    ∃ C, sub C B ∧ A ≈ₛ C := by
  refine ⟨image A F,subImage d h,?_⟩
  obtain ⟨g,s,m,t⟩ := into (A:=A) (B:=image A F) d
    (fun u => (mem_image d).mpr ⟨_,u,rfl⟩)
  apply ofBij
  refine ⟨g,s,⟨m,?_⟩,?_⟩
  · intro _ _ _ a b
    exact k _ _ (m.src a) (m.src b) (((t ..).mp a).2.symm.trans ((t ..).mp b).2)
  intro _ u
  obtain ⟨_,e,rfl⟩ := (mem_image d).mp u
  exact ⟨_,(t ..).mpr ⟨e,rfl⟩⟩

theorem asSubset (h : A ≼ B) : ∃ C, sub C B ∧ A ≈ₛ C := by
  obtain ⟨f,_,i⟩ := h
  exact imageSubset (fnEv f) (fun _ k => at_val i.toMaps k) (fun _ _ => cancel i)

omit [Sets V] in
theorem no_mem (n : ¬Inh A) : A = nil := by
  exact Base.zf.ext fun x => ⟨fun m => (n ⟨x,m⟩).elim,fun k => (not_nil _ k).elim⟩

theorem Inh.up (h : Inh A) (i : A ≼ B) : Inh B := by
  obtain ⟨_,m⟩ := h
  obtain ⟨_,_,f⟩ := i
  exact ⟨_,at_val f.toMaps m⟩

omit [Base V] in
theorem woWidth (o : WO A) : Width A A := ⟨o,le_refl _,fun _ e => e⟩

theorem occupied (d : Fn F) (w : WO W) (e : W ≼ total I F) :
    ∃ T, WO T ∧ sub T I ∧ W ≼ total T F := by
  obtain ⟨f,_,i⟩ := e
  let G (x : V) := left (ev f x)
  have a : Fn G := fun x => (fnEv f x).left
  refine ⟨_,w.image a,subImage a ?_,?_⟩
  · intro _ m
    obtain ⟨_,_,j,_,b⟩ := (mem_total d).mp (at_val i.toMaps m)
    simpa [G,b] using j
  refine (retarget i ?_).cleaned
  intro _ m
  obtain ⟨_,_,j,k,b⟩ := (mem_total d).mp (at_val i.toMaps m)
  change ev f _ ∈ _
  rw [b]
  exact (tag d).mpr ⟨(mem_image a).mpr ⟨_,m,by simp [G,b]⟩,k⟩

theorem transfer (ac : ChoiceWO V) (d : Fn F) (e : Fn G) (h : ∀ i, i ∈ I → F i ≼ G i)
    (w : WO W) (j : W ≼ total I F) : W ≼ total I G := by
  obtain ⟨_,o,s,k⟩ := occupied d w j
  exact k.trans ((totalLe o ac d e fun i n => h i (s i n)).trans (inclLe e s))

theorem pairedWidth (ac : ChoiceWO V) (d : Fn F) (e : Fn G)
    (h : ∀ i, i ∈ I → F i ≈ₛ G i) (w : Width (total I F) W) : Width (total I G) W :=
  ⟨w.wo,transfer ac d e (fun i u => (h i u).fwd) w.wo w.le,
    fun t g => w.bound t (transfer ac e d (fun i u => (h i u).bwd) t g)⟩

theorem boundPlus (a : Width X A) (b : Width Y B) : Width (X ⊕ₛ Y) (A ⊕ₛ B) := by
  refine ⟨a.wo.plus b.wo,plusLe a.le b.le,?_⟩
  rintro W o ⟨f,_,i⟩
  let P (z x : V) := ∃ y, ev f x = pair z y
  have p (z : V) : Pred (P z) :=
    fun x => .ex ((fnEv f x).prev.eq ((Expr.const z).pair .last))
  have l (z T : V) (h : ∀ x, pair z x ∈ X ⊕ₛ Y → x ∈ T) :
      cut W (P z) ≼ T := by
    apply embed (f:=fun x => right (ev f x)) (fun x => (fnEv f x).right)
    · intro _ m
      obtain ⟨w,_,t⟩ := (mem_cut (p z)).mp m
      rw [t,right_pair]
      exact h _ (t ▸ at_val i.toMaps w)
    intro _ _ m n u
    obtain ⟨w,_,t⟩ := (mem_cut (p z)).mp m
    obtain ⟨v,_,r⟩ := (mem_cut (p z)).mp n
    rw [t,r,right_pair,right_pair] at u
    exact cancel i w v (t.trans ((congrArg _ u).trans r.symm))
  have q (z : V) : WO (cut W (P z)) := o.subset fun _ k => ((mem_cut (p z)).mp k).1
  apply Material.embeds.trans _ (plusLe (a.bound (q nil) (l nil X fun _ => mem_left.mp))
    (b.bound (q one) (l one Y fun _ => mem_right.mp)))
  apply coverLe
  intro _ h
  rcases mem_plus.mp (at_val i.toMaps h) with ⟨_,_,t⟩|⟨_,_,t⟩
  · exact .inl ((mem_cut (p nil)).mpr ⟨h,_,t⟩)
  exact .inr ((mem_cut (p one)).mpr ⟨h,_,t⟩)

end
end Material.Cardinals
