import FJ.Lattices.LongShadows.ModelLattice

/-!
# Sign changes and the eleven syndrome parameters

The difference between two choices of lifts of the five mask generators
gives a syndrome matrix.  Pairing integrality and characteristic parity
impose symmetry and a diagonal condition modulo two.  The remaining
eleven entries can be prescribed by signs on the fourteen nonzero
positions in the eights.  This also keeps W₀ fixed.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Model

abbrev Syndrome := Fin 5 → Fin 5 → Int

structure Compatible (F : Syndrome) : Prop where
  symm : ∀ i j, F i j % 2 = F j i % 2
  diag : ∀ i, F i i % 2 = (F 3 i + F 4 i) % 2

def difference (c : Fin 5 → IntVec 23) : Syndrome :=
  fun i j => ip (row i) (c j)

/-- No carry calculations are needed, since we work only with five
generators and write each other lift as a generator plus 2c. -/
theorem difference_compatible (c : Fin 5 → IntVec 23)
    (hi : ∀ i j, ip (addInt (gen i) (smulInt 2 (c i)))
      (addInt (gen j) (smulInt 2 (c j))) % 4 = 0)
    (hp : ∀ i, Parity (addInt (gen i) (smulInt 2 (c i)))) :
    Compatible (difference c) := by
  constructor
  · intro i j
    have h := hi i j
    rw [ip_add, ip_smul, ip_comm _ (gen j), ip_comm _ (c j), ip_add, ip_add,
      ip_smul, ip_smul, ip_comm (c j) (gen i), ip_comm (gen j) (gen i)] at h
    have := gen_integral i j
    unfold difference
    rw [← ip_gen_mod, ← ip_gen_mod]
    omega
  · intro i
    have h := hp i
    have hg := gen_parity i
    unfold Parity at h hg
    rw [ip_add_self, ip_smul_self, ip_add, ip_smul, ip_smul] at h
    have := integer_parity (c i)
    have := ip_gen_mod (c i) i
    unfold difference
    omega

/-- Independent symmetric entries in the order 01, 02, 12, 03, 13,
23, 04, 14, 24, 33, 44. -/
private def freePair (a : Fin 11) : Fin 5 × Fin 5 :=
  match a.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (1, 3)
  | 5 => (2, 3)
  | 6 => (0, 4)
  | 7 => (1, 4)
  | 8 => (2, 4)
  | 9 => (3, 3)
  | _ => (4, 4)

private theorem free_ext {F G : Syndrome} (hF : Compatible F) (hG : Compatible G)
    (h : ∀ a, F (freePair a).1 (freePair a).2 % 2 = G (freePair a).1 (freePair a).2 % 2) :
    ∀ i j, F i j % 2 = G i j % 2 := by
  have h34 : F 3 4 % 2 = G 3 4 % 2 := by
    have := hF.diag 4
    have := hG.diag 4
    omega
  have hoff (i j : Fin 5) (hne : i ≠ j) : F i j % 2 = G i j % 2 := by
    have hs : ∀ i j : Fin 5, i ≠ j → (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
        ∃ a, (i = (freePair a).1 ∧ j = (freePair a).2) ∨
          (i = (freePair a).2 ∧ j = (freePair a).1) := by decide
    rcases hs i j hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h34
    · rw [hF.symm, hG.symm]; exact h34
    · exact h a
    · rw [hF.symm, hG.symm]; exact h a
  intro i j
  by_cases he : i = j
  · subst j
    by_cases h3 : 3 = i
    · subst i; exact h 9
    by_cases h4 : 4 = i
    · subst i; exact h 10
    rw [hF.diag, hG.diag, Int.add_emod, hoff 3 i h3, hoff 4 i h4, ← Int.add_emod]
  · exact hoff i j he

/-- The change in syndromes for a set of sign switches is the sum
of the outer products of their labels. -/
def action (s : IntVec 23) : Syndrome :=
  fun i j => ip (fun k => row i k * row j k) s

private theorem action_compatible (s : IntVec 23) (hs : ∀ k, W k ≠ 0 → s k = 0) :
    Compatible (action s) := by
  constructor
  · intro i j
    unfold action
    rw [show (fun k => row i k * row j k) = fun k => row j k * row i k from
      funext fun _ => Int.mul_comm _ _]
  · intro i
    have h : ∀ i k, W k = 0 →
        row i k * row i k = row 3 k * row i k + row 4 k * row i k := by decide
    unfold action ip
    rw [← sumFinInt_add]
    apply congrArg (· % 2)
    apply sumFinInt_congr
    intro k
    by_cases hk : W k = 0
    · dsimp only
      rw [h i k hk, Int.add_mul]
    · rw [hs k hk]
      simp

/-- For the first three parameters switch an affine four in the
first eight. For each mixed entry switch the six nonzero positions
other than the corresponding basis point. The last two parameters
switch all seven nonzero positions of the respective eight. -/
private def switches (a : Fin 11) (k : Fin 23) : Int :=
  if a.val < 3 then row 3 k * row ⟨2 - a.val, by omega⟩ k
  else
    let i := (freePair a).1
    let j := (freePair a).2
    if W k = 0 ∧ row j k = 1 ∧ (i = j ∨ k.val + 1 ≠ 2 ^ i.val + 2 ^ j.val) then 1 else 0

private theorem switches_fix : ∀ a k, W k ≠ 0 → switches a k = 0 := by decide

private theorem switches_basis : ∀ a b,
    action (switches b) (freePair a).1 (freePair a).2 % 2 = unitInt a b % 2 := by
  decide +kernel

theorem signs_exist {F : Syndrome} (hF : Compatible F) :
    ∃ s : IntVec 23, (∀ k, W k ≠ 0 → s k = 0) ∧
      ∀ i j, action s i j % 2 = F i j % 2 := by
  let c : IntVec 11 := fun a => F (freePair a).1 (freePair a).2
  let s := linCombInt c switches
  have hs (k) (hk : W k ≠ 0) : s k = 0 := by
    apply sumFinInt_zero
    intro a
    rw [switches_fix a k hk, Int.mul_zero]
  refine ⟨s, hs, free_ext (action_compatible s hs) hF ?_⟩
  intro a
  change action s (freePair a).1 (freePair a).2 % 2 = c a % 2
  rw [← ip_unit c a]
  unfold action s
  rw [ip_comb]
  apply sum_mod_congr
  intro b
  exact mul_mod_congr rfl (switches_basis a b)

/-- Changing signs on the coordinates indicated by odd entries of s. -/
def flip (s x : IntVec 23) : IntVec 23 := fun j => if s j % 2 = 0 then x j else -x j

theorem flip_invol (s x : IntVec 23) : flip s (flip s x) = x := by
  funext j
  unfold flip
  split <;> simp_all

theorem flip_add (s x y : IntVec 23) : flip s (addInt x y) = addInt (flip s x) (flip s y) := by
  funext j
  simp only [flip, addInt]
  split <;> omega

theorem flip_smul (s : IntVec 23) (c : Int) (x : IntVec 23) :
    flip s (smulInt c x) = smulInt c (flip s x) := by
  funext j
  simp only [flip, smulInt]
  split <;> grind

theorem flip_ip (s x y : IntVec 23) : ip (flip s x) (flip s y) = ip x y := by
  apply sumFinInt_congr
  intro j
  unfold flip
  split <;> grind

theorem flip_fix {s : IntVec 23} (hs : ∀ k, W k ≠ 0 → s k = 0) : flip s W = W := by
  funext j
  by_cases h : W j = 0
  · simp [flip, h]
  · simp [flip, hs j h]

theorem flip_kernel (s : IntVec 23) {x : IntVec 23} (hx : Kernel x) : Kernel (flip s x) := by
  intro i
  rw [← hx i]
  apply ip_mod_congr
  intro k
  unfold flip
  split <;> omega

private def correction (s x : IntVec 23) : IntVec 23 :=
  fun k => if s k % 2 = 0 then 0 else x k

private theorem correction_ip (s : IntVec 23) (i j : Fin 5) :
    ip (row i) (correction s (gen j)) % 2 = action s i j % 2 := by
  unfold action
  apply sum_mod_congr
  intro k
  rw [Int.mul_assoc]
  apply mul_mod_congr rfl
  unfold correction
  split
  next h => rw [Int.mul_emod, h, Int.mul_zero]
  next h =>
    rw [gen_mod, Int.mul_emod, show s k % 2 = 1 by omega, Int.mul_one, Int.emod_emod]

private theorem correction_vector (s x c : IntVec 23) :
    flip s x = subInt (addInt x (smulInt 2 c))
      (smulInt 2 (addInt (correction s x) c)) := by
  funext k
  simp only [flip, addInt, smulInt, subInt, correction]
  split <;> omega

/-- Independent lifts of the five masks force a copy of the model.
The target can be any integral subgroup, even when it is given inside
a larger ambient lattice. -/
theorem signed_block_in {S : IntVec 23 → Prop} (hS : IsIntSubgroup S)
    (hk : ∀ y, Kernel y → S (smulInt 2 y))
    (hi : ∀ x y, S x → S y → ip x y % 4 = 0)
    (hl : ∀ i, ∃ t, S t ∧ Parity t ∧ ∀ j, t j % 2 = row i j % 2) :
    ∃ s, flip s W = W ∧ ∀ x, Block x → S (flip s x) := by
  have lifts (i) : ∃ c, S (addInt (gen i) (smulInt 2 c)) ∧ Parity (addInt (gen i) (smulInt 2 c)) := by
    obtain ⟨t, ht, hp, hm⟩ := hl i
    obtain ⟨c, rfl⟩ := sub_is_double (x := t) (y := gen i)
      (fun j => (hm j).trans (gen_mod i j).symm)
    exact ⟨c, ht, hp⟩
  let c := fun i => Classical.choose (lifts i)
  have hc (i) : S (addInt (gen i) (smulInt 2 (c i))) ∧ Parity (addInt (gen i) (smulInt 2 (c i))) :=
    Classical.choose_spec (lifts i)
  have hf := difference_compatible c (fun i j => hi _ _ (hc i).1 (hc j).1) (fun i => (hc i).2)
  obtain ⟨s, hs, ha⟩ := signs_exist hf
  let T := fun x => S (flip s x)
  have hT : IsIntSubgroup T := by
    constructor
    · have h : flip s (zeroInt 23) = zeroInt 23 := by funext j; simp [flip, zeroInt]
      exact show S (flip s (zeroInt 23)) from h.symm ▸ hS.zero_mem
    · intro x y hx hy
      unfold T
      rw [flip_add]
      exact hS.add_mem hx hy
    · intro x hx
      unfold T
      rw [show flip s (negInt x) = negInt (flip s x)
        by funext k; simp only [flip, negInt]; split <;> rfl]
      exact hS.neg_mem hx
  refine ⟨s, flip_fix hs, block_generated hT ?_ ?_⟩
  · intro y hy
    rw [flip_smul]
    exact hk _ (flip_kernel s hy)
  · intro i
    have hy : Kernel (addInt (correction s (gen i)) (c i)) := by
      intro j
      have hh := (correction_ip s j i).trans (ha j i)
      unfold difference at hh
      rw [ip_add]
      omega
    rw [correction_vector s (gen i) (c i)]
    exact hS.sub_mem (hc i).1 (hk _ hy)

end FJ.Lattices.LongShadows.IntLattice.Model
