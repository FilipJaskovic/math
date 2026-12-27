import FJ.Lattices.LongShadows.ModelSigns

/-!
# Coordinates on a rank-23 summand

An orthonormal family in a rational space realizes a doubled-coordinate
vector t by the integral lattice vector p if 2p is the indicated
combination of axes. No dimension assumption on the ambient space is
needed. Doubled axes in the lattice ensure all lattice vectors in this
span have such coordinates.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

variable {n : Nat} {L : IntLattice n} {a : Fin 23 → RatVec n}
  {p q w : IntVec n} {t u : IntVec 23}

def Orth (L : IntLattice n) (a : Fin 23 → RatVec n) : Prop :=
  ∀ i j, L.dotQ (a i) (a j) = if i = j then 1 else 0

def Realizes (a : Fin 23 → RatVec n) (t : IntVec 23) (p : IntVec n) : Prop :=
  smulRat 2 (ofInt p) = linCombRat (ofInt t) a

def Present (a : Fin 23 → RatVec n) (t : IntVec 23) : Prop :=
  ∃ p, Realizes a t p

private theorem axes_add (a : Fin 23 → RatVec n) (t u : IntVec 23) :
    linCombRat (ofInt (addInt t u)) a =
      addRat (linCombRat (ofInt t) a) (linCombRat (ofInt u) a) := by
  funext j
  simp only [linCombRat, ofInt, addInt, Rat.intCast_add, Rat.add_mul, sumFinRat_add, addRat]

private theorem axes_neg (a : Fin 23 → RatVec n) (t : IntVec 23) :
    linCombRat (ofInt (negInt t)) a = negRat (linCombRat (ofInt t) a) := by
  funext j
  simp only [linCombRat, ofInt, negInt, Rat.intCast_neg, Rat.neg_mul, sumFinRat_neg, negRat]

private theorem axes_smul (a : Fin 23 → RatVec n) (c : Rat) (z : RatVec 23) :
    linCombRat (smulRat c z) a = smulRat c (linCombRat z a) := by
  funext j
  simp only [linCombRat, smulRat, Rat.mul_assoc, sumFinRat_mul_left]

private theorem axes_unit (a : Fin 23 → RatVec n) (j : Fin 23) :
    linCombRat (ofInt (unitInt j)) a = a j := by
  funext k
  unfold linCombRat
  rw [sumFinRat_congr (g := fun i => if i = j then a i k else 0)
    (fun i => by by_cases h : i = j <;> simp [ofInt, unitInt, h])]
  exact sumFinRat_single j (fun i => a i k)

theorem axes_pairing (L : IntLattice n) (a : Fin 23 → RatVec n) (z : RatVec 23)
    (v : RatVec n) : L.dotQ (linCombRat z a) v = sumFinRat (fun i => z i * L.dotQ (a i) v) := by
  change L.bilin.dot (fun k => sumFinRat (fun i => smulRat (z i) (a i) k)) v = _
  rw [L.bilin.dot_fin_sum_left (f := fun i => smulRat (z i) (a i))]
  exact sumFinRat_congr fun _ => L.bilin.dot_smul_left _ _ _

theorem Orth.coord (h : Orth L a) (z : RatVec 23) (i : Fin 23) :
    L.dotQ (linCombRat z a) (a i) = z i := by
  rw [axes_pairing, sumFinRat_congr (g := fun j => if j = i then z j else 0)
    (fun j => by rw [h]; split <;> simp)]
  exact sumFinRat_single i z

theorem Orth.pair (h : Orth L a) (t u : IntVec 23) :
    L.dotQ (linCombRat (ofInt t) a) (linCombRat (ofInt u) a) = (ip t u : Rat) := by
  rw [axes_pairing, ip, sumFinInt_cast_rat]
  apply sumFinRat_congr
  intro i
  have he : L.dotQ (a i) (linCombRat (ofInt u) a) = ofInt u i :=
    (L.bilin.dot_comm _ _).trans (h.coord _ i)
  rw [he, Rat.intCast_mul]
  rfl

theorem Realizes.add (hp : Realizes a t p) (hq : Realizes a u q) :
    Realizes a (addInt t u) (addInt p q) := by
  unfold Realizes at *
  rw [axes_add, ← hp, ← hq, ofInt_add]
  funext j
  exact Rat.mul_add _ _ _

theorem Realizes.neg (hp : Realizes a t p) : Realizes a (negInt t) (negInt p) := by
  unfold Realizes at *
  rw [axes_neg, ← hp, ofInt_neg]
  funext j
  exact Rat.mul_neg _ _

theorem Realizes.inj (hp : Realizes a t p) (hq : Realizes a t q) : p = q := by
  apply ofInt_inj
  funext j
  have he := congrFun (Eq.trans hp (Eq.symm hq)) j
  simp only [smulRat] at he
  grind

theorem Realizes.span (hp : Realizes a t p) : InSpan a (ofInt p) := by
  refine ⟨smulRat (1/2) (ofInt t), ?_⟩
  unfold Realizes at hp
  rw [axes_smul, ← hp]
  funext j
  simp only [smulRat]
  grind

theorem realizes_double (a : Fin 23 → RatVec n) (t : IntVec 23) (p : IntVec n) :
    Realizes a (smulInt 2 t) p ↔ ofInt p = linCombRat (ofInt t) a := by
  unfold Realizes
  rw [ofInt_smul, axes_smul]
  change smulRat 2 (ofInt p) = smulRat 2 (linCombRat (ofInt t) a) ↔ _
  constructor
  · intro h
    funext j
    have := congrFun h j
    simp only [smulRat] at this
    grind
  · exact congrArg (smulRat 2)

theorem Realizes.dot (hp : Realizes a t p) (hq : Realizes a u q) (h : Orth L a) :
    ip t u = 4 * L.dotI p q := by
  apply Rat.intCast_inj.mp
  rw [← h.pair, Rat.intCast_mul, ← L.dotQ_ofInt]
  unfold Realizes at hp hq
  rw [← hp, ← hq]
  change L.bilin.dot _ _ = 4 * L.bilin.dot _ _
  rw [L.bilin.dot_smul_left, L.bilin.dot_smul_right]
  grind

theorem Realizes.w_pair (hp : Realizes a t p)
    (hc : ∀ i, L.dotQ (ofInt w) (a i) = (W i : Rat)) :
    ip W t = 2 * L.dotI w p := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul, ← L.dotQ_ofInt]
  have he : L.dotQ (ofInt w) (linCombRat (ofInt t) a) = (ip W t : Rat) := by
    rw [show L.dotQ (ofInt w) (linCombRat (ofInt t) a) =
      L.dotQ (linCombRat (ofInt t) a) (ofInt w) from L.bilin.dot_comm _ _]
    rw [axes_pairing, ip, sumFinInt_cast_rat]
    apply sumFinRat_congr
    intro i
    have h : L.dotQ (a i) (ofInt w) = (W i : Rat) :=
      (L.bilin.dot_comm _ _).trans (hc i)
    rw [h, Rat.intCast_mul, Rat.mul_comm]
    rfl
  unfold Realizes at hp
  rw [← he, ← hp]
  exact L.bilin.dot_smul_right _ _ _

theorem Realizes.parity_part (hp : Realizes a t p) (h : Orth L a)
    (hc : ∀ i, L.dotQ (ofInt w) (a i) = (W i : Rat)) (hpw : L.IsPart w p) :
    Parity t := by
  unfold Parity
  rw [hp.dot hp h, hp.w_pair hc, hpw]
  change (4 * L.normI p - 2 * (2 * L.normI p)) % 8 = 0
  omega

theorem present_subgroup (a : Fin 23 → RatVec n) : IsIntSubgroup (Present a) := by
  constructor
  · refine ⟨zeroInt n, ?_⟩
    unfold Realizes
    funext j
    rw [show smulRat 2 (ofInt (zeroInt n)) j = 0 by simp [smulRat, ofInt, zeroInt]]
    exact (sumFinRat_zero _ (fun _ => by simp [ofInt, zeroInt])).symm
  · rintro t u ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨_, hp.add hq⟩
  · rintro t ⟨p, hp⟩
    exact ⟨_, hp.neg⟩

theorem present_integral (h : Orth L a) (t u : IntVec 23)
    (ht : Present a t) (hu : Present a u) : ip t u % 4 = 0 := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨q, hq⟩ := hu
  rw [hp.dot hq h]
  omega

theorem present_mask (h : Orth L a) (hk : ∀ y, Kernel y → Present a (smulInt 2 y))
    (ht : Present a t) : Mask t := by
  intro y hy
  have := present_integral h _ _ ht (hk _ hy)
  rw [ip_smul, ip_comm] at this
  omega

theorem axes_coordinates (h : Orth L a)
    (hd : ∀ j, ∃ p, ofInt p = smulRat 2 (a j))
    (hp : InSpan a (ofInt p)) :
    ∃ t, Realizes a t p ∧ ∀ j, (t j : Rat) = 2 * L.dotQ (ofInt p) (a j) := by
  let d := fun j => Classical.choose (hd j)
  let t : IntVec 23 := fun j => L.dotI p (d j)
  have he (j) : (t j : Rat) = 2 * L.dotQ (ofInt p) (a j) := by
    have hdj : ofInt (d j) = smulRat 2 (a j) := Classical.choose_spec (hd j)
    unfold t
    rw [← L.dotQ_ofInt, hdj]
    exact L.bilin.dot_smul_right _ _ _
  refine ⟨t, ?_, he⟩
  obtain ⟨z, hz⟩ := hp
  have ht : ofInt t = smulRat 2 z := by
    funext j
    unfold ofInt smulRat
    rw [he, hz, h.coord]
  unfold Realizes
  rw [hz, ht, axes_smul]

theorem Frame.present_kernel (h : Frame L w a) :
    ∀ y, Kernel y → Present a (smulInt 2 y) := by
  apply kernel_generated (subgroup_halves (present_subgroup a))
  · intro j
    obtain ⟨p, hp⟩ := h.doubles j
    refine ⟨p, (realizes_double _ _ _).mpr ?_⟩
    rw [ofInt_smul, axes_smul, axes_unit, hp]
    rfl
  · intro i j k hh
    obtain ⟨p, hp⟩ := h.line i j k hh
    refine ⟨p, (realizes_double _ _ _).mpr ?_⟩
    simp only [triple, axes_add, axes_unit, hp]
  · intro i
    obtain ⟨p, hp⟩ := h.first i
    refine ⟨p, (realizes_double _ _ _).mpr ?_⟩
    simp only [triple, axes_add, axes_unit, hp]
  · intro i
    obtain ⟨p, hp⟩ := h.second i
    refine ⟨p, (realizes_double _ _ _).mpr ?_⟩
    simp only [triple, axes_add, axes_unit, hp]

end FJ.Lattices.LongShadows.IntLattice.Model
