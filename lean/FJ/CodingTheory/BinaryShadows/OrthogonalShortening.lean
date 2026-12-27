import FJ.CodingTheory.BinaryShadows.OrthogonalBasic

/-!
Shorten the dual on a coset leader's support. Its radical is the
shortening of the original code. A triangle summand in the shortening
lifts to a length-four repetition summand in the code.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {C : Code n} {x : Word n}

/-- Words supported on the support of `x`. -/
private def supported (x : Word n) : Code n := fun w => ∀ i, x i = false → w i = false

private theorem supported_linear (x : Word n) : Linear (supported x) where
  zero_mem := fun _ _ => rfl
  add_mem := fun hv hw i hi => by rw [plus_apply, hv i hi, hw i hi]; rfl

private theorem supported_dim (x : Word n) : dim (supported x) = weight x := by
  let l := indices fun i => x i = true
  apply dim_unique (supported_linear x)
  rw [← card_all]
  apply card_biject (fun v j => v (l[j.val]'j.isLt))
    (fun z i => if hi : i ∈ l then z ⟨l.idxOf i, List.idxOf_lt_length_of_mem hi⟩ else false)
  · exact fun _ _ => trivial
  · intro _ _ i hi
    have hm : i ∉ l := by simp [l, hi]
    exact dif_neg hm
  · intro v hv
    funext i
    by_cases hi : i ∈ l
    · rw [dif_pos hi]
      exact congrArg v (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi))
    · rw [dif_neg hi]
      exact (hv i (by simpa [l] using hi)).symm
  · intro z _
    funext j
    dsimp only
    rw [dif_pos (List.getElem_mem j.isLt)]
    congr 1
    apply Fin.ext
    exact List.Nodup.idxOf_getElem (nodup_indices _) _ j.isLt

private theorem supported_subtract {w : Word n} (hw : supported x w) :
    weight (x ⊞ w) + weight w = weight x := by
  have ha := weight_add_linear x w
  have he : size (fun i => x i = true ∧ w i = true) = weight w := by
    apply size_eq
    intro i
    have := hw i
    grind
  rw [he] at ha
  omega

private theorem supported_add {v w : Word n} (hw : supported x w)
    (hv : ∀ i, x i = true → v i = false) : weight (v ⊞ w) = weight v + weight w := by
  have ha := weight_add_linear v w
  rw [size_empty (by
    intro i
    have := hv i
    have := hw i
    grind)] at ha
  omega

private theorem graph_bound (least : DualLeader C x) {v w : Word n}
    (hw : supported x w) (hv : ∀ i, x i = true → v i = false)
    (hc : perp C (v ⊞ w)) : weight w ≤ weight v := by
  have ht := least _ hc
  have hs : supported x (x ⊞ w) := (supported_linear x).add_mem (fun _ hi => hi) hw
  rw [← plus_assoc, plus_comm x, plus_assoc, supported_add hs hv] at ht
  have := supported_subtract hw
  omega

private theorem supported_zero (least : DualLeader C x) {w : Word n}
    (hw : supported x w) (hc : perp C w) : w = zero n := by
  have := least w hc
  have := supported_subtract hw
  exact weight_eq_zero_iff.mp (by omega)

/-- Shortening, with the deleted coordinates kept as zero for the pairing. -/
def shortenedDual (C : Code n) (x : Word n) : Code n :=
  perp (addSub C (supported x))

theorem shortenedDual_linear (C : Code n) (x : Word n) : Linear (shortenedDual C x) :=
  Linear.perp _

theorem shortenedDual_iff (h : Linear C) (v : Word n) :
    shortenedDual C x v ↔ perp C v ∧ ∀ i, x i = true → v i = false := by
  constructor
  · intro hv
    refine ⟨fun c hc => hv c ⟨c, zero n, hc, (supported_linear x).zero_mem, by simp⟩, ?_⟩
    intro i hi
    have hu : supported x (unit i) := by
      intro j hj
      have hne : i ≠ j := by grind
      simp [unit, hne]
    have hd := hv (unit i) ⟨zero n, unit i, h.zero_mem, hu, by simp⟩
    rwa [dot_comm, dot_unit] at hd
  · rintro ⟨hv, hv0⟩ _ ⟨c, w, hc, hw, rfl⟩
    rw [dot_add_right, hv c hc, Bool.false_xor]
    unfold dot
    rw [size_empty (by
      intro i
      have := hv0 i
      have := hw i
      grind)]
    rfl

private theorem lift_perp (h : Linear C) {v : Word n} (hv : perp (shortenedDual C x) v) :
    ∃ w, supported x w ∧ C (v ⊞ w) := by
  obtain ⟨c, w, hc, hw, rfl⟩ :=
    (perp_perp (h.addSub (supported_linear x)) v).mp hv
  exact ⟨w, hw, by simpa [plus_assoc] using hc⟩

private theorem shortened_dim (least : DualLeader C x) {A : Code n} (ha : Linear A)
    (hs : ∀ v, A v → perp C v) :
    dim (shortenedDual A x) + dim A + weight x = n := by
  have hz : dim (interSub A (supported x)) = 0 := by
    apply (dim_eq_zero_iff (ha.interSub (supported_linear x))).mpr
    exact fun v hv => supported_zero least hv.2 (hs v hv.1)
  have := dim_addSub_add_dim_interSub ha (supported_linear x)
  have := dim_add_dim_perp (ha.addSub (supported_linear x))
  have := supported_dim x
  unfold shortenedDual
  omega

/-- The radical of the shortened dual is precisely the shortened code. -/
theorem shortenedDual_radical (h : SelfOrthogonal C) (least : DualLeader C x) :
    interSub (shortenedDual C x) (perp (shortenedDual C x)) = shortenedDual (perp C) x := by
  funext v
  apply propext
  rw [shortenedDual_iff (Linear.perp C), perp_perp h.linear]
  constructor
  · rintro ⟨hv, hvp⟩
    obtain ⟨w, hw, hc⟩ := lift_perp h.linear hvp
    obtain ⟨hp, hv0⟩ := (shortenedDual_iff h.linear v).mp hv
    have hpw : perp C w := by
      simpa only [← plus_assoc, plus_self, zero_plus] using
        (Linear.perp C).add_mem hp (h.sub hc)
    rw [supported_zero least hw hpw, plus_zero] at hc
    exact ⟨hc, hv0⟩
  · rintro ⟨hc, hv0⟩
    refine ⟨(shortenedDual_iff h.linear v).mpr ⟨h.sub hc, hv0⟩, fun z hz => ?_⟩
    rw [dot_comm]
    exact ((shortenedDual_iff h.linear z).mp hz).1 v hc

private theorem shortened_active (h : SelfOrthogonal C) (least : DualLeader C x)
    (red : ∀ c, C c → weight c ≠ 2) (i : Fin n) :
    active (shortenedDual C x) i ↔ ¬x i = true := by
  constructor
  · rintro ⟨v, hv, hvi⟩ hi
    have := ((shortenedDual_iff h.linear v).mp hv).2 i hi
    grind
  · intro hi
    apply Classical.byContradiction
    intro no
    have hu : perp (shortenedDual C x) (unit i) := by
      intro v hv
      rw [dot_unit]
      exact inactive no hv
    obtain ⟨w, hw, hc⟩ := lift_perp h.linear hu
    have hv : ∀ j, x j = true → unit i j = false := by
      intro j hj
      have hne : i ≠ j := by grind
      simp [unit, hne]
    have hb := graph_bound least hw hv (h.sub hc)
    have ha := supported_add hw hv
    have he := h.even hc
    rw [weight_unit] at ha hb
    exact red _ hc (by omega)

private theorem complement_weight (x : Word n) : weight (x ⊞ one n) + weight x = n := by
  rw [plus_comm]
  exact supported_subtract (x := one n) (by simp [supported, one]) |>.trans
    (by simpa [weight, one] using (size_all (n := n)))

/-- Parameters used by the Gram-rank anticode bound. -/
structure ShorteningData (C : Code n) (x : Word n) : Prop where
  dimension : dim (shortenedDual C x) + dim C + weight x = n
  length : size (active (shortenedDual C x)) + weight x = n
  rank : dim (shortenedDual C x) -
    dim (interSub (shortenedDual C x) (perp (shortenedDual C x))) = defect C
  maximum : ∀ v, shortenedDual C x v → weight v + 2 * weight x ≤ n

theorem SelfOrthogonal.shortening (h : SelfOrthogonal C) (red : ∀ c, C c → weight c ≠ 2)
    (least : DualLeader C x) : ShorteningData C x := by
  have hd := shortened_dim least h.linear (fun _ hc => h.sub hc)
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [size_eq (shortened_active h least red), Nat.add_comm]
    exact size_compl (fun i => x i = true)
  · rw [shortenedDual_radical h least]
    have := shortened_dim least (Linear.perp C) (fun _ hv => hv)
    have := dim_add_dim_perp h.linear
    unfold defect
    omega
  · intro v hv
    obtain ⟨hp, hv0⟩ := (shortenedDual_iff h.linear v).mp hv
    have hl := least _ ((Linear.perp C).add_mem hp h.one_mem_perp)
    rw [← plus_assoc] at hl
    have ht := complement_weight (x ⊞ v)
    have ha := supported_add (x := x) (w := x) (fun _ hi => hi) hv0
    rw [plus_comm v] at ha
    omega

private theorem weight_one_unit {v : Word n} (hw : weight v = 1) :
    ∃ i : Fin n, v = unit i := by
  obtain ⟨i, hi⟩ := exists_true_of_ne_zero (weight_pos_iff.mp (by omega : 0 < weight v))
  have hs : supported v (unit i) := by
    intro j hj
    have hne : i ≠ j := by grind
    simp [unit, hne]
  have hw' := supported_subtract hs
  rw [weight_unit] at hw'
  have hz := weight_eq_zero_iff.mp (by omega : weight (v ⊞ unit i) = 0)
  exact ⟨i, (plus_cancel_right v (unit i) (unit i)).mp (by rwa [plus_self])⟩

private theorem unit_add_unit {i j : Fin n} (hne : i ≠ j) :
    weight (unit i ⊞ unit j) = 2 := by
  have ha := weight_add_linear (unit i) (unit j)
  rw [weight_unit, weight_unit, size_empty (by simp [unit]; grind)] at ha
  omega

/-- The nonzero positions of a repetition summand of length four. -/
def RepetitionBlock (C : Code n) (u : Word n) : Prop :=
  C u ∧ weight u = 4 ∧ ∀ i j, u i = true → u j = true → same C i j

/-- A triangle in the shortening lifts to a repetition summand. Adding the first
pair to the lifted triple leaves only one coordinate off the leader's support,
so minimality permits at most one coordinate on it. Evenness forces one. -/
theorem SelfOrthogonal.lift_triangle (h : SelfOrthogonal C) (least : DualLeader C x)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : shortenedDual C x (unit i ⊞ unit j))
    (hq : shortenedDual C x (unit i ⊞ unit k))
    (ht : ∀ v, shortenedDual C x v → v k = (v i ^^ v j)) :
    ∃ u, RepetitionBlock C u := by
  let p := unit i ⊞ unit j
  let t := p ⊞ unit k
  obtain ⟨hp', hp0⟩ := (shortenedDual_iff h.linear _).mp hp
  obtain ⟨hq', hq0⟩ := (shortenedDual_iff h.linear _).mp hq
  have hxk : x k = false := by
    apply Bool.eq_false_iff.mpr
    intro hk
    have hh := hq0 k hk
    simp [unit, hik] at hh
  have hk0 : ∀ a, x a = true → unit k a = false := by
    intro a ha
    have hne : k ≠ a := by grind
    simp [unit, hne]
  have ht0 : ∀ a, x a = true → t a = false := by
    intro a ha
    unfold t p
    rw [plus_apply, hp0 a ha, hk0 a ha]
    rfl
  have hw3 : weight t = 3 := by
    have ha := weight_add_linear p (unit k)
    have hw2 : weight p = 2 := unit_add_unit hij
    rw [hw2, weight_unit, size_empty (by simp [p, unit]; grind)] at ha
    unfold t
    omega
  have htp : perp (shortenedDual C x) t := by
    intro v hv
    simp only [t, p, dot_add, dot_unit, ht v hv, Bool.xor_self]
  obtain ⟨w, hw, hc⟩ := lift_perp h.linear htp
  have hcw : perp C (unit k ⊞ w) := by
    have hh := (Linear.perp C).add_mem hp' (h.sub hc)
    change perp C (p ⊞ ((p ⊞ unit k) ⊞ w)) at hh
    simpa only [← plus_assoc, plus_self, zero_plus] using hh
  have hb := graph_bound least hw hk0 hcw
  rw [weight_unit] at hb
  have ha := supported_add hw ht0
  have he := h.even hc
  have hw1 : weight w = 1 := by omega
  have hw4 : weight (t ⊞ w) = 4 := by omega
  obtain ⟨l, rfl⟩ := weight_one_unit hw1
  refine ⟨_, hc, hw4, ?_⟩
  intro a b hua hub c hcc
  have hpv := hp' c hcc
  have hqv := hq' c hcc
  have hlv := hcw c hcc
  simp only [dot_add, dot_unit] at hpv hqv hlv
  have same_i : ∀ a, (t ⊞ unit l) a = true → c a = c i := by
    intro d hd
    simp only [t, p, plus_apply, unit] at hd
    grind
  exact (same_i a hua).trans (same_i b hub).symm

end
end FJ.BinaryShadows
