import FJ.Combinatorics.MaximalDeterminants.Bordered

/-!
Parallel classes of an affine plane. Only the incidence identities are
required, so neither subgroups nor coordinates over a field are needed.
-/

namespace FJ.MaxDet

variable {α β γ η ι : Type}

/-- Matrix-valued finite sum. -/
def msum (K : List ι) (A : ι → Matrix α β) : Matrix α β :=
  fun i j => total K (fun k => A k i j)

def lineLift (K : List ι) (L : ι → Matrix γ γ) (A : ι → Matrix α β) :=
  msum K (fun k => tensor (L k) (A k))

theorem mm_tensor (X : List α) (Y : List β) {μ ν : Type}
    (A : Matrix γ α) (B : Matrix η β) (C : Matrix α μ) (D : Matrix β ν) :
    mm (pairs X Y) (tensor A B) (tensor C D) = tensor (mm X A C) (mm Y B D) := by
  funext i j
  unfold mm tensor
  rw [← total_product]
  apply total_congr
  intro k _; grind

theorem mm_msum (K : List ι) (J : List β) (A : ι → Matrix α β) (B : Matrix β γ) :
    mm J (msum K A) B = msum K (fun k => mm J (A k) B) := by
  funext i j
  simp only [mm,msum,← total_mul]
  exact total_comm J K _

theorem msum_mm (K : List ι) (J : List β) (A : Matrix α β) (B : ι → Matrix β γ) :
    mm J A (msum K B) = msum K (fun k => mm J A (B k)) := by
  funext i j
  simp only [mm,msum,← mul_total]
  exact total_comm J K _

theorem gram_msum (K : List ι) (J : List β) (A : ι → Matrix α β) :
    gram J (msum K A) =
      msum K (fun i => msum K (fun j => mm J (A i) (transpose (A j)))) := by
  have t : transpose (msum K A) = msum K (fun k => transpose (A k)) := rfl
  rw [gram,t,mm_msum]; simp only [msum_mm]

structure Parallel [DecidableEq ι] (X : List γ) (K : List ι)
    (L : ι → Matrix γ γ) (b : Rat) : Prop where
  indices : K.Nodup
  pointCount : (X.length : Rat) = b*b
  lineSize : ∀ l ∈ K, ∀ x ∈ X, total X (L l x) = b
  meets : ∀ i ∈ K, ∀ j ∈ K, ∀ x ∈ X, ∀ y ∈ X,
    mm X (L i) (transpose (L j)) x y = 1 + δ i j * (b*L i x y-1)

structure AffinePlane [DecidableEq ι] (X : List γ) (K : List ι)
    (L : ι → Matrix γ γ) (b : Rat) : Prop extends Parallel X K L b where
  count : (K.length : Rat) = b+1
  self : ∀ i ∈ K, ∀ x ∈ X, L i x x = 1
  direction : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i ∈ K, ∀ j ∈ K, L j x y = δ i j

variable [DecidableEq ι] {X : List γ} {K : List ι} {L : ι → Matrix γ γ} {b : Rat}
  {I : List α} {J : List β} {A : ι → Matrix α β}

theorem Parallel.gram_lift (h : Parallel X K L b) (A : ι → Matrix α β) (J : List β)
    {x y : γ} (hx : x ∈ X) (hy : y ∈ X) (u v : α) :
    gram (pairs X J) (lineLift K L A) (x,u) (y,v) =
    gram J (msum K A) u v +
    total K (fun l => (b*L l x y-1) * gram J (A l) u v) := by
  unfold lineLift
  rw [gram_msum,gram_msum,msum,msum,← total_add]
  apply total_congr
  intro i hi
  rw [msum,msum,gram,← total_δ h.indices hi
      (fun j => (b*L i x y-1) * mm J (A i) (transpose (A j)) u v),← total_add]
  apply total_congr
  intro j hj
  rw [transpose_tensor,mm_tensor,tensor]
  dsimp only
  rw [h.meets i hi j hj x hx y hy]; grind

theorem Parallel.constant (h : Parallel X K L b) (A : ι → Matrix α β) (J : List β)
    (C : Matrix β η) {x : γ} (hx : x ∈ X) (u : α) (v : η) :
    mm (pairs X J) (lineLift K L A) (fun z i => C z.2 i) (x,u) v =
    b * mm J (msum K A) C u v := by
  unfold lineLift
  rw [mm_msum,mm_msum,msum,msum,← mul_total]
  apply total_congr
  intro i hi
  simp only [mm,total_pairs,tensor,Rat.mul_assoc,mul_total,total_mul]
  rw [h.lineSize i hi x hx]

theorem AffinePlane.lift_signs (h : AffinePlane X K L b) (g : ∀ i ∈ K, Signs (A i) I J)
    (s : Signs (msum K A) I J) : Signs (lineLift K L A) (pairs X I) (pairs X J) := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy
  obtain ⟨r,t⟩ := mem_pairs.mp hx
  obtain ⟨p,q⟩ := mem_pairs.mp hy
  change Sign (total K (fun i => L i x y * A i u v))
  by_cases e : x = y
  · subst y
    rw [total_congr (g := fun i => A i u v) (fun i hi => by rw [h.self i hi x r,Rat.one_mul])]
    exact s u t v q
  obtain ⟨i,hi,z⟩ := h.direction x r y p e
  rw [total_congr (g := fun j => δ i j * A j u v) (fun j hj => by rw [z j hj]),
      total_δ h.indices hi (fun j => A j u v)]
  exact g i hi u t v q

variable [DecidableEq γ] [DecidableEq α]

omit [DecidableEq α] in
theorem AffinePlane.sum (h : AffinePlane X K L b) {x y : γ} (hx : x ∈ X) (hy : y ∈ X) :
    total K (fun i => L i x y) = 1 + b*δ x y := by
  by_cases e : x = y
  · subst y
    rw [total_congr (g := fun _ => 1) (fun i hi => h.self i hi x hx),total_const,h.count,δ_self]
    grind
  obtain ⟨i,hi,t⟩ := h.direction x hx y hy e
  rw [total_congr t,δ_zero e,← Rat.mul_one (total K _),← total_mul,
      total_δ h.indices hi (fun _ => 1)]
  grind

theorem AffinePlane.gram (h : AffinePlane X K L b) {a : Rat}
    (f : ∀ i ∈ K, Orthogonal I J (A i) a) :
    ∀ x ∈ pairs X I, ∀ y ∈ pairs X I,
      FJ.MaxDet.gram (pairs X J) (lineLift K L A) x y =
      (b*b*a)*δ x y + (FJ.MaxDet.gram J (msum K A) x.2 y.2 - a*δ x.2 y.2) := by
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy
  obtain ⟨r,t⟩ := mem_pairs.mp hx
  obtain ⟨p,q⟩ := mem_pairs.mp hy
  rw [h.gram_lift A J r p u v,δ_pair]
  rw [total_congr (g := fun l => (b*L l x y-1) * (a*δ u v))
    (fun l hl => by rw [f l hl u t v q]),total_mul,total_sub,mul_total,h.sum r p,total_const,h.count]
  dsimp only
  grind

theorem AffinePlane.lift_hadamard (h : AffinePlane X K L b)
    (f : ∀ i ∈ K, Hadamard I J (A i)) (s : Hadamard I J (msum K A)) :
    Hadamard (pairs X I) (pairs X J) (lineLift K L A) := by
  refine ⟨h.lift_signs (fun i hi => (f i hi).1) s.1,?_⟩
  intro x hx y hy
  rw [h.gram (fun i hi => (f i hi).2) x hx y hy,
    s.2 x.2 (mem_pairs.mp hx).2 y.2 (mem_pairs.mp hy).2,length_pairs,Rat.natCast_mul,h.pointCount]
  grind

end FJ.MaxDet
