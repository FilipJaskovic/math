import FJ.Combinatorics.MaximalDeterminants.BandValues

/-! Equivalence by signed permutations with arbitrary changes of index type. -/

namespace FJ.MaxDet

variable {α β γ η : Type} {I : List α} {J : List β} {H : Matrix α β}
  {K : List γ} {L : List η} {A : Matrix γ η}

def Equivalent (I : List α) (J : List β) (H : Matrix α β) (K : List γ) (L : List η)
    (A : Matrix γ η) : Prop :=
  ∃ (f : γ → α) (g : η → β) (u : γ → Rat) (v : η → Rat),
    (K.map f).Perm I ∧ (L.map g).Perm J ∧ (∀ i ∈ K, Sign (u i)) ∧ (∀ j ∈ L, Sign (v j)) ∧
    ∀ i ∈ K, ∀ j ∈ L, A i j = v j*(u i*H (f i) (g j))

theorem Equivalent.det_sq (h : Equivalent I J H K L A) :
    minor H I J * minor H I J = minor A K L * minor A K L := by
  obtain ⟨f,g,u,v,p,q,s,t,e⟩ := h
  obtain ⟨a,ha,y⟩ := row_perm p
  obtain ⟨b,hb,z⟩ := row_perm q
  let B := fun i j => H (f i) (g j)
  let C := fun i j => u i * B i j
  have t₁ : minor A K L = prod L v * (prod K u * (a*(b * minor H I J))) := by
    rw [minor_congr e,← minor_transpose]
    change minor (fun j i => v j * transpose C j i) L K = _
    rw [scale_rows,minor_transpose,show minor C K L = prod K u * minor B K L from scale_rows K B u L,
      show minor B K L = minor H (K.map f) (L.map g) from (minor_map H f g K L).symm,
      y H,← minor_transpose H I _,z (transpose H),minor_transpose]
  rw [t₁,(prod_sign t).square_mul,(prod_sign s).square_mul,
    (Sign.of_sq ha).square_mul,(Sign.of_sq hb).square_mul]

namespace Band

variable [DecidableEq α] {n : Rat}

def PairForm (I : List α) (J : List β) (H : Matrix α β) (n : Rat) : Prop :=
  ∃ (R : List α) (S : List β) (P T : Matrix α β),
    R.Nodup ∧ S.Nodup ∧ R.length = J.length/2 ∧ R.length = S.length ∧
    Weighing R S P T (n/4) ∧
    Equivalent I J H (tagged R R) (tagged S S) (signedBlocks P T)

theorem Tight.pairForm [DecidableEq β] (t : Tight I J H n) : PairForm I J H n := by
  obtain ⟨R,S,f,g,P,T,a,b,l,h,r⟩ := t.normal_form
  let u := fun i => quarter J H n i (f i)
  let v := fun j => quarter I (transpose H) n j (g j)
  have d := (List.nodup_append.mp (a.cover.symm.nodup t.rows)).1
  have e := (List.nodup_append.mp (b.cover.symm.nodup t.cols)).1
  refine ⟨R,S,P,T,d,e,by have := b.size; omega,l,h,Sum.elim id f,Sum.elim id g,
    Sum.elim (fun _ => 1) u,Sum.elim (fun _ => 1) v,?_,?_,?_,?_,?_⟩
  · simpa [tagged,List.map_map,Function.comp_def] using a.cover
  · simpa [tagged,List.map_map,Function.comp_def] using b.cover
  · rintro (i|i) hi
    · exact .inl rfl
    exact a.sign i (mem_right.mp hi)
  · rintro (j|j) hj
    · exact .inl rfl
    exact b.sign j (mem_right.mp hj)
  rintro (i|i) hi (j|j) hj <;> simp only [mem_left,mem_right] at hi hj <;>
    have s := r i hi j hj <;>
    simp [signedBlocks,join,addM,subM,u,v,Rat.one_mul] <;> grind

theorem PairForm.squared (v : PairForm I J H n) :
    minor H I J * minor H I J = (n*n-16)^(J.length/2) := by
  obtain ⟨R,S,P,T,d,e,p,l,w,h⟩ := v
  rw [h.det_sq,w.det_sq d e l,p,show 16*(n/4*(n/4)-1) = n*n-16 by grind]

theorem PairForm.value (v : PairForm I J H n) (g : Shape I J H n) :
    AtValue I J H (matchingValue n (J.length/4)) := by
  have h := g.four
  have z := g.pos
  have t : (n⁻¹*n⁻¹)*(n*n-16) = 1-16/n^2 := by
    simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.inv_mul_rev]
    grind
  rw [AtValue,normalized_det g.cols g.equal,v.squared,g.size,g.equal,matchingValue,
    ← pow_sum,show J.length/4+J.length/4 = J.length/2 by omega,← t,power_product,
    power_product,← pow_sum,show J.length/2+J.length/2 = J.length by omega]

end Band
end FJ.MaxDet
