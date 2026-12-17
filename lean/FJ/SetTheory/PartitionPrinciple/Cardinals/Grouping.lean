import FJ.SetTheory.PartitionPrinciple.Cardinals.Prescriptions

/-! Internal labels for the distinct sizes in an arbitrary family.
Each component of the profile is represented by an initial segment
of a single wellorder too large for the union of the family. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {T I A B H L J a b c d e f X Y : V} {F G P : V → V}
variable {Γ : Type u} {ρ : Vars V Γ} {x y z w : Γ → V}

theorem Expr.profile (B H : V) (u : Expr ρ w) (v : Expr ρ x)
    (k : Expr ρ y) (l : Expr ρ z) :
    Formula ρ (fun s => Profile B H (w s) (x s) (y s) (z s)) := by
  have g : Formula ρ (fun s => Width (w s) (x s) ∧ Copies (w s) H (y s) ∧
      Copies (w s) B (z s) ∧ w s ≈ₛ Cardinals.normal H B (x s) (y s) (z s)) :=
    .and (u.width v) (.and (u.copies (.const H) k)
      (.and (u.copies (.const B) l) (u.same (Expr.normal H B v k l))))
  exact g.change fun _ => ⟨fun ⟨p,q,r,s⟩ => ⟨p,q,r,s⟩,
    fun t => ⟨t.width,t.mid,t.top,t.nf⟩⟩

theorem Profile.replace (p : Profile B H X a b c)
    (u : a ≈ₛ d) (v : b ≈ₛ e) (j : c ≈ₛ f) : Profile B H X d e f :=
  ⟨p.width.replace u,p.mid.replace v,p.top.replace j,
    p.nf.trans ⟨normalLe u.fwd v.fwd j.fwd,normalLe u.bwd v.bwd j.bwd⟩⟩

def least (T L : V) (R : V → V → Prop) (i : V) := pick (first T L (R i))

omit [Sets V] in
theorem fnLeast {R : V → V → Prop} (o : OrderOn T L) (h : Pred₂ R) : Fn (least T L R) := by
  intro Δ σ v i
  apply Expr.pick (p:=fun s => first T L (R (v s)))
  · exact .and (Expr.last.mem (.const T)) (.and (h i.prev .last)
      (.all (.imp (Expr.last.mem (.const T)) (.imp (h i.prev.prev .last)
        ((Expr.const L).edge Expr.last.prev .last)))))
  exact fun _ _ _ u w => o.one u w

theorem isLeast {R : V → V → Prop} (o : OrderOn T L) (h : Pred₂ R) (i : V)
    (a : ∃ x, x ∈ T ∧ R i x) : first T L (R i) (least T L R i) := by
  obtain ⟨x,k⟩ := o.find (p:=R i) (fun u => h (.const _) (.term u)) a
  have e : least T L R i = x := pick_unique k (fun _ b => o.one b k)
  rwa [e]

theorem grouping (t : Basis B H) (I : V) (g : Fn F) :
    ∃ T P A D E, Prescription H I F T P A D E ∧ T = image I P ∧
      (∀ i j, i ∈ I → j ∈ I → (P i = P j ↔ F i ≈ₛ F j)) ∧
      ∀ v, v ∈ T → ∃ a b c, Profile B H (A v) a b c ∧ A v = normal H B a b c := by
  obtain ⟨J,⟨l,o⟩,n⟩ := large t.seed (un (image I F))
  have u : WO J := ⟨l,o⟩
  let K := J ⊗ J ⊗ J
  obtain ⟨r,h⟩ := u.prod (u.prod u)
  let d v := seg J l (left v)
  let e v := seg J l (left (right v))
  let f v := seg J l (right (right v))
  have a : Fn d := fun v => (Expr.const J).seg (.const l) v.left
  have b : Fn e := fun v => (Expr.const J).seg (.const l) v.right.left
  have c : Fn f := fun v => (Expr.const J).seg (.const l) v.right.right
  let R i v := Profile B H (F i) (d v) (e v) (f v)
  have p : Pred₂ R := fun i v => Expr.profile B H (g i) (a v) (b v) (c v)
  let P := least K r R
  have y : Fn P := fnLeast h p
  have w (i : V) (m : i ∈ I) : first K r (R i) (P i) := by
    apply isLeast h p
    obtain ⟨_,_,_,s⟩ := t.profile (F i)
    have v : F i ≼ un (image I F) := sub_le fun _ q =>
      mem_un.mpr ⟨_,(mem_image g).mpr ⟨i,m,rfl⟩,q⟩
    have j : ¬J ≼ _ := fun z => n (z.trans (s.width.le.trans v))
    obtain ⟨x₁,l₁,g₁⟩ := asSegment o s.width.wo j
    obtain ⟨x₂,l₂,g₂⟩ := asSegment o s.mid.wo (fun z => j (z.trans (s.mid_le t)))
    obtain ⟨x₃,l₃,g₃⟩ := asSegment o s.top.wo (fun z =>
      j (z.trans ((s.top_le t).trans (s.mid_le t))))
    refine ⟨_,product.mpr ⟨l₁,product.mpr ⟨l₂,l₃⟩⟩,?_⟩
    simpa [R,d,e,f] using s.replace g₁.symm g₂.symm g₃.symm
  let A v := normal H B (d v) (e v) (f v)
  have z : Fn A := fun v => Expr.normal H B (a v) (b v) (c v)
  have a' (i : V) (m : i ∈ I) : F i ≈ₛ A (P i) := (w _ m).2.1.nf
  have sk : sub (image I P) K := subImage y (fun _ m => (w _ m).1)
  obtain ⟨_,_,q⟩ := withCounts t ((show WO K from ⟨r,h⟩).subset sk) y z
    (fun i m => (mem_image y).mpr ⟨i,m,rfl⟩) a'
  refine ⟨_,_,_,_,_,q,rfl,?_,?_⟩
  · intro i j m k
    constructor
    · intro eq
      exact (a' i m).trans (by rw [eq]; exact (a' j k).symm)
    intro eq
    apply h.one (w _ m)
    have v := w _ k
    exact ⟨v.1,v.2.1.move eq.symm,fun _ r u => v.2.2 _ r (u.move eq)⟩
  intro _ j
  obtain ⟨i,m,rfl⟩ := (mem_image y).mp j
  exact ⟨_,_,_,(w _ m).2.1.move (a' _ m),rfl⟩

end
end Material.Cardinals
