import FJ.Combinatorics.MaximalDeterminants.SignedMatching

/-! Exact determinant of an arbitrary linear combination of the
identity and a signed fixed-point-free involution. -/

namespace FJ.MaxDet

variable {α β : Type} {I K : List α} {A : Matrix α α} {i k : α}

theorem isolated_pair (e : ∀ l ∈ K, A l i = 0) (f : ∀ l ∈ K, A l k = 0)
    (u : ∀ l ∈ K, A i l = 0) :
    det A (i::k::K) = (A i i*A k k-A i k*A k i) * det A K := by
  rw [det,expand,lap_cons,lap_cons,lap_zero _ u,minor_isolated k k K f,minor_isolated k i K e]
  unfold det; grind

variable [DecidableEq α]

def matchingGram (n r : Rat) (A : Matrix α α) : Matrix α α :=
  fun i j => n*δ i j + r*A i j

theorem Matching.det_step (g : Matching I A) (d : I.Nodup)
    (hi : i ∈ I) (hk : k ∈ I) (s : Sign (A i k)) (n r : Rat) :
    det (matchingGram n r A) I = (n*n-r*r)*det (matchingGram n r A) (rest I [i,k]) := by
  let G := matchingGram n r A
  have t := g.off hi s.nz
  have a : (i::k::rest I [i,k]).Perm I :=
    rest_perm d (E := [i,k]) (by simp [t]) (by simp [hi,hk])
  have b (l : α) (hl : l ∈ rest I [i,k]) : G i l = 0 := by
    obtain ⟨hl,ne⟩ := mem_rest.mp hl; simp at ne
    unfold G matchingGram
    rw [δ_zero (Ne.symm ne.1),g.elsewhere hi s.nz hk hl ne.2]; grind
  have v : Symmetric G := by intro x y; unfold G matchingGram; rw [δ_symm,g.symm x y]
  have e (l : α) (hl : l ∈ rest I [i,k]) : G l i = 0 := by rw [v l i]; exact b l hl
  have f (l : α) (hl : l ∈ rest I [i,k]) : G l k = 0 := by
    obtain ⟨hl,ne⟩ := mem_rest.mp hl; simp at ne
    rw [v l k]; unfold G matchingGram
    rw [δ_zero (Ne.symm ne.2),g.elsewhere hk (by rw [g.symm k i]; exact s.nz) hi hl ne.1]; grind
  change det G I = (n*n-r*r)*det G _
  rw [← simultaneous_perm a G,isolated_pair e f b,v k i]
  have p := s.square
  unfold G matchingGram
  rw [δ_self,δ_self,δ_zero t,g.hollow i hi,g.hollow k hk]; grind

theorem Matching.det_formula (g : Matching I A) (d : I.Nodup) (n r : Rat) :
    det (matchingGram n r A) I = (n*n-r*r)^(I.length/2) := by
  suffices v : ∀ m : Nat, ∀ T : List α, T.length ≤ m → Matching T A → T.Nodup →
      det (matchingGram n r A) T = (n*n-r*r)^(T.length/2) from v I.length I (Nat.le_refl _) g d
  intro m
  induction m with
  | zero =>
    intro T h _ _
    have : T = [] := by simpa using h
    simp [this,det]
  | succ m ih =>
    intro T t p q
    by_cases v : T = []
    · simp [v,det]
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil T v
    obtain ⟨k,hk,e,_⟩ := p.partner i hi
    have r₁ := p.off hi e.nz
    have h := rest_length q (E := [i,k]) (by simp [r₁]) (by simp [hi,hk])
    simp only [List.length_cons,List.length_nil] at h
    rw [p.det_step q hi hk e,ih (rest T [i,k]) (by omega) (p.remaining hi hk e.nz)
      (q.filter _),show T.length/2 = (rest T [i,k]).length/2+1 by omega,Rat.pow_succ,Rat.mul_comm]

namespace Band

variable [DecidableEq β] {J : List β} {H : Matrix α β} {n : Rat}

theorem Tight.det_sq (g : Tight I J H n) :
    minor H I J * minor H I J = (n*n-16)^(I.length/2) := by
  have e : gram J H = matchingGram n 4 (quarter J H n) :=
    funext fun i => funext (g.gram_decomp i)
  rw [← gram_det g.cols H I g.equal,e,g.matching.det_formula g.rows,show (4 : Rat)*4 = 16 by grind]

end Band
end FJ.MaxDet
