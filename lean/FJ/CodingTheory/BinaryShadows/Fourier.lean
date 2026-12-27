import FJ.CodingTheory.BinaryShadows.Linear

/-!
## Integer character sums on binary spaces

Orthogonality and inversion give the rigidity of the excess-one case.
Disjoint linear supports allow the two character minima to be attained
simultaneously.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

/-- Sign of a boolean: `false ↦ 1`, `true ↦ -1`. -/
def bsign (b : Bool) : Int := if b then -1 else 1

theorem bsign_xor (a b : Bool) : bsign (a ^^ b) = bsign a * bsign b := by
  cases a <;> cases b <;> rfl

theorem bsign_mul_self (a : Bool) : bsign a * bsign a = 1 := by
  cases a <;> rfl

/-- Sign of a nonzero integer: `+1` if positive, `-1` if nonpositive. -/
def isign (z : Int) : Int := if 0 < z then 1 else -1

theorem isign_sq (z : Int) : isign z * isign z = 1 := by
  unfold isign; split <;> rfl

theorem isign_mul_pos {z : Int} (hz : z ≠ 0) : 1 ≤ isign z * z := by
  unfold isign; split <;> omega

/-- Signed character sum `∑_u a(u) (-1)^(lam · u)`. -/
def charSum {r : Nat} (a : Word r → Int) (lam : Word r) : Int :=
  sumInt fun u => a u * bsign (dot lam u)

variable {n : Nat}

theorem bsign_ne_zero (b : Bool) : bsign b ≠ 0 := by
  cases b <;> decide

theorem sumInt_mono {f g : Word n → Int} (h : ∀ u, f u ≤ g u) :
    sumInt f ≤ sumInt g ∧ (sumInt f = sumInt g → ∀ u, f u = g u) := by
  have aux (l : List (Word n)) :
      listSumInt (l.map f) ≤ listSumInt (l.map g) ∧
      (listSumInt (l.map f) = listSumInt (l.map g) → ∀ u ∈ l, f u = g u) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have := h x
      simp only [List.map_cons, listSumInt_cons, List.forall_mem_cons]
      exact ⟨by omega, fun he => ⟨by omega, ih.2 (by omega)⟩⟩
  have ha := aux (allWords n)
  exact ⟨ha.1, fun he u => ha.2 he u (mem_allWords u)⟩

theorem sumInt_comm {m : Nat} (g : Word n → Word m → Int) :
    sumInt (fun x => sumInt (fun y => g x y)) =
    sumInt (fun y => sumInt (fun x => g x y)) := by
  unfold sumInt
  suffices ∀ l : List (Word n),
      listSumInt (l.map fun x => listSumInt ((allWords m).map fun y => g x y)) =
      listSumInt ((allWords m).map fun y => listSumInt (l.map fun x => g x y)) from
    this (allWords n)
  intro l
  induction l with
  | nil =>
    simp only [List.map_nil, listSumInt_nil]
    exact (listSumInt_map_zero _).symm
  | cons x l ih =>
    simp only [List.map_cons, listSumInt_cons]
    rw [ih, ← listSumInt_map_add]

/-- Character orthogonality on any subspace, without choosing coordinates. -/
theorem sum_bsign_subspace {U : Code n} (hU : Linear U) (lam : Word n) :
    sumInt (fun u => if U u then bsign (dot lam u) else 0) =
      if perp U lam then (card U : Int) else 0 := by
  by_cases hp : perp U lam
  · rw [if_pos hp, ← sumInt_indicator]
    apply sumInt_congr
    intro u
    by_cases hu : U u
    · simp [hu, hp u hu, bsign]
    · simp [hu]
  rw [if_neg hp]
  obtain ⟨v, hv, hv1⟩ : ∃ v, U v ∧ dot lam v = true :=
    Classical.byContradiction fun h => hp fun v hv =>
      Bool.eq_false_iff.mpr fun hv1 => h ⟨v, hv, hv1⟩
  let f := fun u => if U u then bsign (dot lam u) else 0
  have flip : ∀ u, f (u ⊞ v) = -1 * f u := by
    intro u
    by_cases hu : U u
    · simp only [f, hu, hU.add_mem hu hv, ↓reduceIte, dot_add_right, bsign_xor, hv1]
      rw [show bsign true = -1 from rfl, Int.mul_comm]
    · have hnot : ¬U (u ⊞ v) := fun h => hu (by
        have := hU.add_mem h hv
        simpa [plus_assoc] using this)
      simp [f, hu, hnot]
  have h := sumInt_shift v f
  rw [sumInt_congr flip, sumInt_mul] at h
  change sumInt f = 0
  omega

theorem sum_bsign (u : Word n) :
    sumInt (fun lam => bsign (dot lam u)) = if u = zero n then (2 ^ n : Int) else 0 := by
  have htop : Linear (fun _ : Word n => True) := ⟨trivial, fun _ _ => trivial⟩
  have hp : perp (fun _ => True) u ↔ u = zero n := by
    refine ⟨fun h => funext fun i => ?_, by rintro rfl v _; simp⟩
    have := h (unit i) trivial
    rwa [dot_comm, dot_unit] at this
  have h := sum_bsign_subspace htop u
  simpa [hp, card_all, dot_comm u] using h

/-- Walsh inversion in unnormalized form. -/
theorem charSum_inverse (a : Word n → Int) (v : Word n) :
    charSum (charSum a) v = (2 ^ n : Int) * a v := by
  have expand : ∀ lam, charSum a lam * bsign (dot v lam) =
      sumInt (fun u => a u * bsign (dot lam (u ⊞ v))) := by
    intro lam
    unfold charSum
    rw [dot_comm v, Int.mul_comm, ← sumInt_mul]
    apply sumInt_congr
    intro u
    rw [dot_add_right, bsign_xor, Int.mul_comm (bsign (dot lam v)), Int.mul_assoc]
  change sumInt _ = _
  rw [sumInt_congr expand, sumInt_comm]
  have collapse : ∀ u, sumInt (fun lam => a u * bsign (dot lam (u ⊞ v))) =
      if u = v then (2 ^ n : Int) * a v else 0 := by
    intro u
    rw [sumInt_mul, sum_bsign]
    by_cases huv : u = v
    · subst huv; simp [Int.mul_comm]
    · have hne : u ⊞ v ≠ zero n := fun h => huv (by
        have := congrArg (· ⊞ v) h
        simpa [plus_assoc] using this)
      simp [huv, hne]
  rw [sumInt_congr collapse, sumInt_single]

theorem sum_charSum (a : Word n → Int) :
    sumInt (charSum a) = (2 ^ n : Int) * a (zero n) := by
  have h := charSum_inverse a (zero n)
  change sumInt (fun u => charSum a u * bsign (dot (zero n) u)) = _ at h
  simpa only [dot_zero_left, show bsign false = 1 from rfl, Int.mul_one] using h

theorem charSum_neg {a : Word n → Int} (ha0 : a (zero n) = 0)
    {v : Word n} (hv : a v ≠ 0) : ∃ lam, charSum a lam < 0 := by
  apply Classical.byContradiction
  intro h
  have hn : ∀ lam, 0 ≤ charSum a lam := fun lam => Int.not_lt.mp fun ht => h ⟨lam, ht⟩
  have hz := (sumInt_mono hn).2 (by rw [sumInt_zero, sum_charSum, ha0, Int.mul_zero])
  have he := charSum_inverse a v
  have hzero : charSum (charSum a) v = 0 := sumInt_of_eq_zero fun lam => by
    rw [← hz lam, Int.zero_mul]
  have hpos : (0 : Int) < 2 ^ n := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  rw [hzero] at he
  exact (Int.mul_eq_zero.mp he.symm).elim (by omega) hv

theorem charSum_nonpos {a : Word n → Int} (ha0 : a (zero n) = 0) :
    ∃ lam, charSum a lam ≤ 0 := by
  by_cases h : ∃ v, a v ≠ 0
  · obtain ⟨v, hv⟩ := h
    obtain ⟨lam, he⟩ := charSum_neg ha0 hv
    exact ⟨lam, Int.le_of_lt he⟩
  · have hz : ∀ u, a u = 0 := fun u => Classical.byContradiction fun hu => h ⟨u, hu⟩
    exact ⟨zero n, Int.le_of_eq (sumInt_of_eq_zero fun u => by simp [hz])⟩

/-- If all signed sums are at least `-1`, every occupied coefficient is
the value of a single character. Indeed the transform after adding the
origin is nonnegative, so any frequency of positive mass works. -/
theorem charSum_one_rigid {a : Word n → Int} (ha0 : a (zero n) = 0)
    (h : ∀ lam, -1 ≤ charSum a lam) :
    ∃ mu, ∀ u, a u ≠ 0 → a u = bsign (dot mu u) := by
  let b := fun u => (if u = zero n then (1 : Int) else 0) + a u
  have hb : ∀ lam, 0 ≤ charSum b lam := by
    intro lam
    have he : ∀ u, b u * bsign (dot lam u) =
        (if u = zero n then 1 else 0) + a u * bsign (dot lam u) := by
      intro u
      by_cases hu : u = zero n
      · subst hu; simp [b, bsign]
      · simp [b, hu]
    unfold charSum
    rw [sumInt_congr he, sumInt_add, sumInt_single]
    change 0 ≤ 1 + charSum a lam
    have := h lam
    omega
  have htotal : sumInt (charSum b) = 2 ^ n := by
    rw [sum_charSum]; simp [b, ha0]
  have hpos : (0 : Int) < 2 ^ n := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  obtain ⟨mu, hmu⟩ : ∃ mu, 0 < charSum b mu := by
    apply Classical.byContradiction
    intro hn
    have hzero := sumInt_of_eq_zero (f := charSum b) fun lam =>
      Int.le_antisymm (Int.not_lt.mp fun hlt => hn ⟨lam, hlt⟩) (hb lam)
    omega
  refine ⟨mu, ?_⟩
  intro u hu
  have hu0 : u ≠ zero n := fun e => hu (e ▸ ha0)
  have hbu : b u = a u := by simp [b, hu0]
  let f := fun lam => isign (a u) * (charSum b lam * bsign (dot u lam))
  have hle : ∀ lam, f lam ≤ charSum b lam := by
    intro lam
    have := hb lam
    unfold f isign bsign
    split <;> split <;> omega
  have hf : sumInt f = (2 ^ n : Int) * (isign (a u) * a u) := by
    unfold f
    rw [sumInt_mul]
    change _ * charSum (charSum b) u = _
    rw [charSum_inverse, hbu, ← Int.mul_assoc, Int.mul_comm (isign _), Int.mul_assoc]
  obtain ⟨hle', heq⟩ := sumInt_mono hle
  have hs : isign (a u) * a u = 1 := by
    rw [hf, htotal, ← Int.mul_one (2 ^ n : Int)] at hle'
    exact Int.le_antisymm (Int.le_of_mul_le_mul_left (by simpa using hle') hpos)
      (isign_mul_pos hu)
  have he := heq (by rw [hf, hs, Int.mul_one, htotal]) mu
  unfold f at he
  rw [dot_comm] at he
  unfold isign at hs he
  unfold bsign at he ⊢
  split at hs <;> simp only [*, ↓reduceIte] at he <;> split at he <;> simp_all <;> omega

/-- Two arbitrary characters on disjoint subspaces extend simultaneously.
The sum of their annihilators has zero perpendicular. -/
theorem glue_characters {U W : Code n} (hU : Linear U) (hW : Linear W)
    (hdisj : ∀ u, U u → W u → u = zero n) (lam mu : Word n) :
    ∃ theta, (∀ u, U u → dot theta u = dot lam u) ∧
      (∀ u, W u → dot theta u = dot mu u) := by
  have hall : addSub (perp U) (perp W) (lam ⊞ mu) := by
    apply (perp_perp ((Linear.perp U).addSub (Linear.perp W)) _).mp
    intro x hx
    have hxU := (perp_perp hU x).mp fun y hy =>
      hx y ⟨y, zero n, hy, (Linear.perp W).zero_mem, by simp⟩
    have hxW := (perp_perp hW x).mp fun y hy =>
      hx y ⟨zero n, y, (Linear.perp U).zero_mem, hy, by simp⟩
    rw [hdisj _ hxU hxW, dot_zero_right]
  obtain ⟨a, b, ha, hb, he⟩ := hall
  have he' : lam ⊞ a = mu ⊞ b := by
    have h := congrArg (fun z => (lam ⊞ z) ⊞ b) he
    simpa [plus_assoc, ← plus_assoc lam lam] using h.symm
  exact ⟨lam ⊞ a, fun u hu => by simp [dot_add, ha _ hu],
    fun u hu => by simp [he', dot_add, hb _ hu]⟩

theorem charSum_add {a b c : Word n → Int} (h : ∀ u, a u = b u + c u) (lam : Word n) :
    charSum a lam = charSum b lam + charSum c lam := by
  unfold charSum
  rw [← sumInt_add]
  exact sumInt_congr fun u => by rw [h, Int.add_mul]

theorem charSum_glue {U W : Code n} {a b c : Word n → Int} (hU : Linear U) (hW : Linear W)
    (hdisj : ∀ u, U u → W u → u = zero n) (h : ∀ u, a u = b u + c u)
    (hb : ∀ u, b u ≠ 0 → U u) (hc : ∀ u, c u ≠ 0 → W u) (lam mu : Word n) :
    ∃ theta, charSum a theta = charSum b lam + charSum c mu := by
  obtain ⟨theta, h₁, h₂⟩ := glue_characters hU hW hdisj lam mu
  refine ⟨theta, ?_⟩
  rw [charSum_add h]
  congr 1
  · apply sumInt_congr
    intro u
    by_cases hu : b u = 0
    · simp [hu]
    · rw [h₁ u (hb u hu)]
  · apply sumInt_congr
    intro u
    by_cases hu : c u = 0
    · simp [hu]
    · rw [h₂ u (hc u hu)]

end
end FJ.BinaryShadows
