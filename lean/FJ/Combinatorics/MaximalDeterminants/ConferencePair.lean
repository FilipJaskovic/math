import FJ.Combinatorics.MaximalDeterminants.WeighingGram

/-! A construction from an arbitrary Hadamard matrix and two conference
matrices of its order. Taking both conference matrices skew suffices. -/

namespace FJ.MaxDet

variable {α : Type} [DecidableEq α] {I : List α} {L D H : Matrix α α}

structure Conference (I : List α) (L : Matrix α α) : Prop where
  diag : ∀ i ∈ I, L i i = 0
  off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Sign (L i j)
  gramEq : Orthogonal I I L (I.length-1)

theorem Skew.conference (h : Skew I L) : Conference I L :=
  ⟨fun _ hi => h.self hi,h.off,h.gramEq⟩

theorem Skew.hadamard (h : Skew I L) (d : I.Nodup) : Hadamard I I (addId L) := by
  constructor
  · intro i hi k hk
    by_cases q : i = k
    · subst k; unfold addId addM; rw [δ_self,h.self hi,Rat.add_zero]; exact .inl rfl
    unfold addId addM; rw [δ_zero q,Rat.zero_add]; exact h.off i hi k hk q
  intro i hi k hk
  have t : gram I (addId L) i k = δ i k + L k i + L i k + gram I L i k := by
    have e (j : α) : addId L i j * addId L k j =
        δ i j*δ k j + δ i j*L k j + δ k j*L i j + L i j*L k j := by
      unfold addId addM; grind
    rw [gram_at,dot,total_congr (fun j _ => e j),total_add,total_add,total_add,
      total_δ d hi (δ k),total_δ d hi (L k),total_δ d hk (L i),δ_symm k i]; rfl
  rw [t,h.gramEq i hi k hk,h.skew i hi k hk]; grind

def surround (H : Matrix α α) := join δ H (fun x y => -H y x) δ
def separated (L D : Matrix α α) := join L (fun _ _ => 0) (fun _ _ => 0) D

theorem surround_gram (h : Hadamard I I H) (d : I.Nodup) (p : 0 < I.length) :
    Orthogonal (tagged I I) (tagged I I) (surround H) (I.length+1) := by
  have v := h.transposed d d rfl p
  have f (i k : α) (hi : i ∈ I) (hk : k ∈ I) :
      gram (tagged I I) (surround H) (.inl i) (.inr k) = 0 := by
    rw [gram_at,dot,total_tagged]
    simp only [surround,join]
    rw [total_δ d hi (fun j => -H j k),total_congr (l := I)
      (g := fun j => δ k j*H i j) (fun j _ => Rat.mul_comm _ _),total_δ d hk (H i)]
    grind
  rintro (i|i) hi (k|k) hk <;> simp only [mem_left,mem_right] at hi hk
  · rw [gram_at,dot,total_tagged]
    simp only [surround,join]
    rw [total_δ d hi (δ k),δ_symm k i,show total I (fun j => H i j*H k j) = _ from h.2 i hi k hk]
    simp only [δ,Sum.inl.injEq]; grind
  · rw [f i k hi hk,δ_zero (by simp),Rat.mul_zero]
  · rw [gram_symm,f k i hk hi,δ_zero (by simp),Rat.mul_zero]
  rw [gram_at,dot,total_tagged]
  simp only [surround,join]
  rw [total_δ d hi (δ k),δ_symm k i,total_congr (l := I) (g := fun j => H j i * H j k)
    (fun j _ => by grind),show total I (fun j => H j i*H j k) = _ from v.2 i hi k hk]
  simp only [δ,Sum.inr.injEq]; grind

theorem separated_gram (l : Conference I L) (t : Conference I D) :
    Orthogonal (tagged I I) (tagged I I) (separated L D) (I.length-1) := by
  rintro (i|i) hi (k|k) hk <;> simp only [mem_left,mem_right] at hi hk <;>
    rw [gram_at,dot,total_tagged] <;> simp [separated,join,δ,Rat.add_zero,Rat.zero_add]
  · have := l.gramEq i hi k hk
    simpa [gram_at,dot,δ] using this
  have := t.gramEq i hi k hk
  simpa [gram_at,dot,δ] using this

theorem conference_pair (h : Hadamard I I H) (l : Conference I L) (t : Conference I D)
    (d : I.Nodup) (p : 0 < I.length) :
    Weighing (tagged I I) (tagged I I) (surround H) (separated L D) I.length := by
  have f {A : Matrix α α} (g : Conference I A) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
      Sign (δ i j + A i j) ∧ Sign (δ i j - A i j) := by
    by_cases e : i = j
    · subst j; rw [δ_self,g.diag i hi]; unfold Sign; grind
    rw [δ_zero e]; have := g.off i hi j hj e; unfold Sign at *; grind
  refine ⟨?_,?_,surround_gram h d p,separated_gram l t⟩
  · rintro (i|i) hi (j|j) hj <;> simp only [mem_left,mem_right] at hi hj <;>
      simp only [addM,surround,separated,join,Rat.add_zero]
    · exact (f l hi hj).1
    · exact h.1 i hi j hj
    · have := h.1 j hj i hi; unfold Sign at *; grind
    exact (f t hi hj).1
  rintro (i|i) hi (j|j) hj <;> simp only [mem_left,mem_right] at hi hj <;>
    simp only [subM,surround,separated,join]
  · exact (f l hi hj).2
  · have := h.1 i hi j hj; unfold Sign at *; grind
  · have := h.1 j hj i hi; unfold Sign at *; grind
  exact (f t hi hj).2

end FJ.MaxDet
