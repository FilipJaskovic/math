import FJ.SetTheory.PartitionPrinciple.Cardinals.Assembly

/-! The exact range for a constant prescription on any index set.
The amount available is the product of the second coordinates of
the index set and of the summand. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {T B H I J A C D M N r a b c d e f X : V} {F G : V → V}

theorem Spectrum.via (p : Spectrum B H I F C M)
    (h : ∀ X, Realizes I F X ↔ Realizes J G X) (u : C ≈ₛ D) (w : M ≈ₛ N) :
    Spectrum B H J G D N := by
  have q := p.replace (G:=F) (fun _ _ => .refl _) u w
  exact ⟨q.ord,fun m => q.scale m,q.inside,fun g v =>
    q.between ((h _).mpr ⟨_,g,v,.refl _⟩),fun S s => (h _).mp (q.attain S s)⟩

theorem Spectrum.reindex (p : Spectrum B H I F C M) (a : Injection (el I) (el J) r)
    (k : Onto (el J) r) (u : ∀ i, i ∈ I → G (ev r i) ≈ₛ F i) :
    Spectrum B H J G C M := by
  obtain ⟨_,b,j,v⟩ := inverse a k
  apply p.via _ (.refl _) (.refl _)
  intro X
  refine ⟨fun h => pullRealization h b j ?_,fun h => pullRealization h a k u⟩
  intro i m
  have y := (u _ (at_val b.toMaps m)).symm
  rwa [v _ m] at y

theorem repeatBlock (ac : ChoiceWO V) (o : WO T)
    (p : Spectrum B H I (fun _ => A) (I ⊗ A) M) :
    Spectrum B H (T ⊗ I) (fun _ => A) ((T ⊗ I) ⊗ A) (T ⊗ M) := by
  have u := assembleSpectrum (B:=B) (H:=H) (K:=fun _ => I) (F:=fun _ => A)
    (C:=fun _ => I ⊗ A) (M:=fun _ => M) ac o (fnConst I) (fnConst A)
    (fnConst (I ⊗ A)) (fnConst M) (fun _ _ => p)
  rw [const_total,const_total,const_total] at u
  exact u.replace (fun _ _ => .refl _) (assoc _ _ _).symm (.refl _)

theorem constantSpectrum (t : Basis B H) (h : LargeFibre B H)
    (p : Profile B H I a b c) (q : Profile B H A d e f) :
    Spectrum B H I (fun _ => A) (I ⊗ A) (b ⊗ e) := by
  have l := repeatBlock t.ac p.mid.wo (parentSpectrum t h q)
  have r := repeatBlock t.ac p.top.wo (childSpectrum t A)
  have z : c ⊗ nil = (nil : V) := by
    have k := swapLe c nil
    rw [nil_prod] at k
    exact le_empty k
  rw [z] at r
  have k := constPlus (woBlock t A p.width.wo) (constPlus l r)
  exact k.via (fun _ => moveIndex p.nf.symm) (p.nf.symm.prod (.refl _))
    ((nil_plus _).trans (plus_nil _))

theorem constantRange (t : Basis B H) (h : LargeFibre B H)
    (p : Copies I H b) (q : Copies A H e) :
    Spectrum B H I (fun _ => A) (I ⊗ A) (b ⊗ e) := by
  obtain ⟨_,_,_,v⟩ := t.profile I
  obtain ⟨_,_,_,w⟩ := t.profile A
  exact (constantSpectrum t h v w).replace (fun _ _ => .refl _) (.refl _)
    ((v.mid.unique p).prod (w.mid.unique q))

end
end Material.Cardinals
