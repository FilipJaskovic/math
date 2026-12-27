import FJ.Lattices.LongShadows.Lattice

/-!
Codes over `ℤ/mℤ`, represented by their full inverse images in `ℤⁿ`.
The membership and orthogonality tests are on arbitrary integer lifts. No choice
of free generators modulo `m` is part of the representation.
-/

namespace FJ.Combinatorics.PartialHadamards
open FJ.Lattices.LongShadows

variable {m n : Nat}

def ones (n : Nat) : IntVec n := fun _ => 1

def dotI (x y : IntVec n) : Int := sumFinInt fun i => x i * y i

theorem dotI_std (x y : IntVec n) :
    dotI x y = (IntLattice.stdLattice n).dotI x y := by
  unfold dotI IntLattice.dotI dotIntGram
  apply sumFinInt_congr
  intro i
  rw [sumFinInt_congr (g := fun j => if j = i then x j * y j else 0) (fun j => by
    by_cases h : j = i
    · subst j; simp [IntLattice.stdLattice]
    · simp [IntLattice.stdLattice, h, Ne.symm h])]
  rw [sumFinInt_single]

theorem dotI_comm (x y : IntVec n) : dotI x y = dotI y x :=
  sumFinInt_congr fun _ => Int.mul_comm _ _

theorem dotI_zero_left (x : IntVec n) : dotI (zeroInt n) x = 0 :=
  sumFinInt_zero _ fun _ => Int.zero_mul _

theorem dotI_zero_right (x : IntVec n) : dotI x (zeroInt n) = 0 :=
  sumFinInt_zero _ fun _ => Int.mul_zero _

theorem dotI_add_left (x y z : IntVec n) :
    dotI (addInt x y) z = dotI x z + dotI y z := by
  simp only [dotI, addInt, Int.add_mul, sumFinInt_add]

theorem dotI_add_right (x y z : IntVec n) :
    dotI x (addInt y z) = dotI x y + dotI x z := by
  simp only [dotI, addInt, Int.mul_add, sumFinInt_add]

theorem dotI_sub_left (x y z : IntVec n) :
    dotI (subInt x y) z = dotI x z - dotI y z := by
  simp only [dotI, subInt, Int.sub_mul, sumFinInt_sub]

theorem dotI_sub_right (x y z : IntVec n) :
    dotI x (subInt y z) = dotI x y - dotI x z := by
  simp only [dotI, subInt, Int.mul_sub, sumFinInt_sub]

theorem dotI_neg_left (x y : IntVec n) : dotI (negInt x) y = -dotI x y := by
  simp only [dotI, negInt, Int.neg_mul, sumFinInt_neg]

theorem dotI_neg_right (x y : IntVec n) : dotI x (negInt y) = -dotI x y := by
  simp only [dotI, negInt, Int.mul_neg, sumFinInt_neg]

theorem dotI_smul_left (a : Int) (x y : IntVec n) :
    dotI (smulInt a x) y = a * dotI x y := by
  simp only [dotI, smulInt, Int.mul_assoc, sumFinInt_mul_left]

theorem dotI_smul_right (a : Int) (x y : IntVec n) :
    dotI x (smulInt a y) = a * dotI x y := by
  rw [dotI_comm, dotI_smul_left, dotI_comm y x]

theorem dotI_ones_left (x : IntVec n) : dotI (ones n) x = sumFinInt x :=
  sumFinInt_congr fun _ => Int.one_mul _

theorem dotI_ones_right (x : IntVec n) : dotI x (ones n) = sumFinInt x :=
  sumFinInt_congr fun _ => Int.mul_one _

theorem dotI_unit_left (i : Fin n) (x : IntVec n) : dotI (unitInt i) x = x i := by
  rw [dotI, sumFinInt_congr (g := fun j => if j = i then x j else 0) (fun j => by
    by_cases h : j = i <;> simp [unitInt, h]), sumFinInt_single]

theorem dotI_unit_right (x : IntVec n) (i : Fin n) : dotI x (unitInt i) = x i := by
  rw [dotI_comm, dotI_unit_left]

theorem dotI_linComb_left {k : Nat} (a : IntVec k) (v : Fin k → IntVec n) (x : IntVec n) :
    dotI (linCombInt a v) x = sumFinInt fun i => a i * dotI (v i) x := by
  simp only [dotI_std, IntLattice.dotI_linComb_left]

theorem dotI_linComb_right {k : Nat} (x : IntVec n) (a : IntVec k) (v : Fin k → IntVec n) :
    dotI x (linCombInt a v) = sumFinInt fun i => a i * dotI x (v i) := by
  simp only [dotI_std, IntLattice.dotI_linComb_right]

/-- A submodule of `(ℤ/mℤ)ⁿ` given by an additive subgroup containing `mℤⁿ`. -/
structure ModCode (m n : Nat) where
  carrier : IntVec n → Prop
  subgroup : IsIntSubgroup carrier
  multiple_mem : ∀ x, carrier (smulInt (m : Int) x)

namespace ModCode

instance : CoeFun (ModCode m n) (fun _ => IntVec n → Prop) := ⟨carrier⟩
instance : Membership (IntVec n) (ModCode m n) := ⟨carrier⟩
instance : LE (ModCode m n) := ⟨fun C D => ∀ {x}, x ∈ C → x ∈ D⟩

variable (C D : ModCode m n)

theorem ext {D : ModCode m n} (h : ∀ x, x ∈ C ↔ x ∈ D) : C = D := by
  cases C; cases D
  congr
  exact funext fun x => propext (h x)

theorem le_refl : C ≤ C := fun hx => hx

theorem le_trans {A B C : ModCode m n} (hab : A ≤ B) (hbc : B ≤ C) : A ≤ C :=
  fun hx => hbc (hab hx)

theorem le_antisymm {C D : ModCode m n} (hcd : C ≤ D) (hdc : D ≤ C) : C = D :=
  C.ext fun _ => ⟨fun hx => hcd hx, fun hx => hdc hx⟩

theorem zero_mem : zeroInt n ∈ C := C.subgroup.zero_mem

theorem add_mem {x y : IntVec n} (hx : x ∈ C) (hy : y ∈ C) : addInt x y ∈ C :=
  C.subgroup.add_mem hx hy

theorem neg_mem {x : IntVec n} (hx : x ∈ C) : negInt x ∈ C :=
  C.subgroup.neg_mem hx

theorem sub_mem {x y : IntVec n} (hx : x ∈ C) (hy : y ∈ C) : subInt x y ∈ C :=
  C.subgroup.sub_mem hx hy

theorem smul_mem (a : Int) {x : IntVec n} (hx : x ∈ C) : smulInt a x ∈ C :=
  C.subgroup.smul_mem a hx

theorem linComb_mem {k : Nat} (a : IntVec k) (v : Fin k → IntVec n) (hv : ∀ i, v i ∈ C) :
    linCombInt a v ∈ C :=
  C.subgroup.linComb_mem a v hv

def inter : ModCode m n where
  carrier x := x ∈ C ∧ x ∈ D
  subgroup := {
    zero_mem := ⟨C.zero_mem, D.zero_mem⟩
    add_mem := fun hx hy => ⟨C.add_mem hx.1 hy.1, D.add_mem hx.2 hy.2⟩
    neg_mem := fun hx => ⟨C.neg_mem hx.1, D.neg_mem hx.2⟩ }
  multiple_mem x := ⟨C.multiple_mem x, D.multiple_mem x⟩

theorem mem_inter {x : IntVec n} : x ∈ C.inter D ↔ x ∈ C ∧ x ∈ D := Iff.rfl

theorem inter_le_left : C.inter D ≤ C := fun hx => hx.1

theorem inter_le_right : C.inter D ≤ D := fun hx => hx.2

theorem inter_comm : C.inter D = D.inter C :=
  (C.inter D).ext fun _ => and_comm

def add : ModCode m n where
  carrier x := ∃ a ∈ C, ∃ b ∈ D, addInt a b = x
  subgroup := {
    zero_mem := ⟨_, C.zero_mem, _, D.zero_mem, rfl⟩
    add_mem := by
      rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
      refine ⟨_, C.add_mem ha hc, _, D.add_mem hb hd, ?_⟩
      funext i; simp only [addInt]; omega
    neg_mem := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine ⟨_, C.neg_mem ha, _, D.neg_mem hb, ?_⟩
      funext i; simp only [addInt, negInt]; omega }
  multiple_mem x := ⟨_, C.multiple_mem x, _, D.zero_mem, by funext i; simp [addInt, zeroInt]⟩

theorem mem_add {x : IntVec n} :
    x ∈ C.add D ↔ ∃ a ∈ C, ∃ b ∈ D, addInt a b = x := Iff.rfl

theorem le_add_left : C ≤ C.add D :=
  fun hx => ⟨_, hx, _, D.zero_mem, by funext i; simp [addInt, zeroInt]⟩

theorem le_add_right : D ≤ C.add D :=
  fun hx => ⟨_, C.zero_mem, _, hx, by funext i; simp [addInt, zeroInt]⟩

theorem add_comm : C.add D = D.add C := by
  apply ext
  intro x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, funext fun _ => Int.add_comm _ _⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, funext fun _ => Int.add_comm _ _⟩

def perp : ModCode m n where
  carrier x := ∀ {y}, y ∈ C → (m : Int) ∣ dotI x y
  subgroup := {
    zero_mem := fun _ => by rw [dotI_zero_left]; exact Int.dvd_zero _
    add_mem := fun {_ _} hx hy {_} hz => by rw [dotI_add_left]; exact Int.dvd_add (hx hz) (hy hz)
    neg_mem := fun {_} hx {_} hz => by rw [dotI_neg_left, Int.dvd_neg]; exact hx hz }
  multiple_mem x := fun _ => by rw [dotI_smul_left]; exact Int.dvd_mul_right _ _

theorem mem_perp {x : IntVec n} :
    x ∈ C.perp ↔ ∀ {y}, y ∈ C → (m : Int) ∣ dotI x y := Iff.rfl

theorem le_perp_perp : C ≤ C.perp.perp := by
  intro x hx y hy
  rw [dotI_comm]
  exact hy hx

theorem perp_antitone {C D : ModCode m n} (h : C ≤ D) : D.perp ≤ C.perp :=
  fun {_} hx {_} hy => hx (h hy)

theorem perp_add : (C.add D).perp = C.perp.inter D.perp := by
  apply ext
  intro x
  constructor
  · intro hx
    exact ⟨perp_antitone (C.le_add_left D) hx, perp_antitone (C.le_add_right D) hx⟩
  · rintro ⟨hc, hd⟩ _ ⟨a, ha, b, hb, rfl⟩
    rw [dotI_add_right]
    exact Int.dvd_add (hc ha) (hd hb)

def IsIsotropic : Prop := C ≤ C.perp

def IsSelfDual : Prop := C.perp = C

/-- The extra all-ones condition is imposed only on codes used for counting rows. -/
structure IsCode : Prop where
  selfDual : C.IsSelfDual
  ones_mem : ones n ∈ C

section
variable {C D}

theorem IsIsotropic.orth (h : C.IsIsotropic) {x y : IntVec n} (hx : x ∈ C) (hy : y ∈ C) :
    (m : Int) ∣ dotI x y := h hx hy

theorem IsIsotropic.of_le (h : D.IsIsotropic) (hcd : C ≤ D) : C.IsIsotropic :=
  fun {_} hx {_} hy => h.orth (hcd hx) (hcd hy)

theorem IsSelfDual.mem_iff (h : C.IsSelfDual) {x : IntVec n} :
    x ∈ C ↔ x ∈ C.perp := by rw [show C.perp = C from h]

theorem IsSelfDual.isIsotropic (h : C.IsSelfDual) : C.IsIsotropic :=
  fun hx => h.mem_iff.mp hx

theorem IsSelfDual.orth (h : C.IsSelfDual) {x y : IntVec n} (hx : x ∈ C) (hy : y ∈ C) :
    (m : Int) ∣ dotI x y := h.mem_iff.mp hx hy

theorem IsCode.mem_iff (h : C.IsCode) {x : IntVec n} :
    x ∈ C ↔ x ∈ C.perp := h.selfDual.mem_iff

theorem IsCode.isIsotropic (h : C.IsCode) : C.IsIsotropic := h.selfDual.isIsotropic

theorem IsCode.orth (h : C.IsCode) {x y : IntVec n} (hx : x ∈ C) (hy : y ∈ C) :
    (m : Int) ∣ dotI x y := h.selfDual.orth hx hy

end

/-- The extension of `C` using an auxiliary self-dual module `B`. -/
def extend (B C : ModCode m n) : ModCode m n := C.add (B.inter C.perp)

theorem le_extend (B C : ModCode m n) : C ≤ B.extend C := C.le_add_left _

/-- Span modulo `m`, including all multiples of the modulus. -/
def span (m : Nat) (P : IntVec n → Prop) : ModCode m n where
  carrier x := ∀ D : ModCode m n, (∀ {y}, P y → y ∈ D) → x ∈ D
  subgroup := {
    zero_mem := fun D _ => D.zero_mem
    add_mem := fun hx hy D hD => D.add_mem (hx D hD) (hy D hD)
    neg_mem := fun hx D hD => D.neg_mem (hx D hD) }
  multiple_mem x := fun D _ => D.multiple_mem x

theorem mem_span (m : Nat) {P : IntVec n → Prop} {x : IntVec n} (hx : P x) :
    x ∈ span m P := fun _ h => h hx

theorem span_le {P : IntVec n → Prop} {C : ModCode m n} (h : ∀ {x}, P x → x ∈ C) :
    span m P ≤ C := fun hx => hx C h

theorem span_mono (m : Nat) {P Q : IntVec n → Prop} (h : ∀ {x}, P x → Q x) :
    span m P ≤ span m Q := span_le fun hx => mem_span m (h hx)

theorem mem_perp_span {P : IntVec n → Prop} {x : IntVec n} :
    x ∈ (span m P).perp ↔ ∀ {y}, P y → (m : Int) ∣ dotI x y := by
  constructor
  · exact fun hx {_} hy => hx (mem_span m hy)
  · intro hx
    let D : ModCode m n := {
      carrier y := (m : Int) ∣ dotI x y
      subgroup := {
        zero_mem := by rw [dotI_zero_right]; exact Int.dvd_zero _
        add_mem := fun ha hb => by rw [dotI_add_right]; exact Int.dvd_add ha hb
        neg_mem := fun ha => by rw [dotI_neg_right, Int.dvd_neg]; exact ha }
      multiple_mem y := by rw [dotI_smul_right]; exact Int.dvd_mul_right _ _ }
    exact fun {_} hy => span_le (C := D) (fun hz => hx hz) hy

theorem span_isIsotropic {P : IntVec n → Prop} (h : ∀ {x y}, P x → P y → (m : Int) ∣ dotI x y) :
    (span m P).IsIsotropic :=
  by
    apply span_le
    intro x hx
    rw [mem_perp_span]
    exact fun hy => h hx hy

/-- Canonical representatives of the ambient module. -/
def allWords (m : Nat) : (n : Nat) → List (IntVec n)
  | 0 => [zeroInt 0]
  | n+1 => (List.range m).flatMap fun a =>
      (allWords m n).map fun x => Fin.cases (a : Int) x

theorem allWords_length (m n : Nat) : (allWords m n).length = m^n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords, List.length_flatMap]
    simp only [List.length_map, ih]
    change ((List.range m).map (Function.const Nat (m^n))).sum = _
    rw [List.map_const, List.length_range, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem mem_allWords {x : IntVec n} :
    x ∈ allWords m n ↔ ∀ i, 0 ≤ x i ∧ x i < (m : Int) := by
  induction n with
  | zero =>
    have : x = zeroInt 0 := funext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i, fun _ => by simp [allWords, this]⟩
  | succ n ih =>
    rw [allWords, List.mem_flatMap]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]
        rw [List.mem_range] at ha
        omega
      · simpa using (ih.mp hy j)
    · intro hx
      have h := hx 0
      refine ⟨(x 0).toNat, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
      refine ⟨fun i => x i.succ, ih.mpr (fun i => hx i.succ), ?_⟩
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simp only [Fin.cases_zero]
      omega

theorem allWords_nodup (m n : Nat) : (allWords m n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords]
    suffices ∀ l : List Nat, l.Nodup →
        (l.flatMap fun (a : Nat) => (allWords m n).map fun x =>
          Fin.cases (motive := fun _ => Int) (a : Int) x).Nodup from this _ List.nodup_range
    intro l hl
    induction l with
    | nil => simp
    | cons a l ihl =>
      obtain ⟨han, hnd⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_on ih (fun u _ v _ h => funext fun i => by
        simpa using congrFun h i.succ), ihl hnd, ?_⟩
      rintro x hx y hy rfl
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hy
      obtain ⟨v, _, he⟩ := List.mem_map.mp hv
      have : b = a := Int.ofNat_inj.mp (by simpa using congrFun he 0)
      exact han (this ▸ hb)

/-- Reduction to the half-open cube of residues. -/
def residue (m : Nat) (x : IntVec n) : IntVec n := fun i => x i % (m : Int)

theorem residue_add_multiple (m : Nat) (x z : IntVec n) :
    residue m (addInt x (smulInt (m : Int) z)) = residue m x :=
  funext fun _ => Int.add_mul_emod_self_left _ _ _

theorem exists_residue (m : Nat) (x : IntVec n) :
    ∃ z, x = addInt (residue m x) (smulInt (m : Int) z) :=
  ⟨fun i => x i / (m : Int), funext fun _ => (Int.emod_add_mul_ediv _ _).symm⟩

theorem mem_residue {x : IntVec n} : residue m x ∈ C ↔ x ∈ C := by
  obtain ⟨z, hz⟩ := exists_residue m x
  constructor
  · intro hx
    rw [hz]
    exact C.add_mem hx (C.multiple_mem z)
  · intro hx
    have he : residue m x = subInt x (smulInt (m : Int) z) := by
      funext i
      have := congrFun hz i
      simp only [addInt, subInt] at *
      omega
    rw [he]
    exact C.sub_mem hx (C.multiple_mem z)

open Classical in
noncomputable def words : List (IntVec n) := (allWords m n).filter fun x => x ∈ C

noncomputable def card : Nat := C.words.length

theorem words_nodup : C.words.Nodup :=
  (allWords_nodup _ _).sublist List.filter_sublist

theorem mem_words {x : IntVec n} :
    x ∈ C.words ↔ x ∈ C ∧ ∀ i, 0 ≤ x i ∧ x i < (m : Int) := by
  simp only [words, List.mem_filter, decide_eq_true_eq, mem_allWords, and_comm]

theorem residue_mem_words (hm : 0 < m) {x : IntVec n} (hx : x ∈ C) :
    residue m x ∈ C.words :=
  C.mem_words.mpr ⟨C.mem_residue.mpr hx, fun i =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩

theorem residue_of_mem_words {x : IntVec n} (hx : x ∈ C.words) :
    residue m x = x := by
  funext i
  obtain ⟨h₁, h₂⟩ := (C.mem_words.mp hx).2 i
  exact Int.emod_eq_of_lt h₁ h₂

theorem exists_word (hm : 0 < m) {x : IntVec n} (hx : x ∈ C) :
    ∃ y ∈ C.words, ∃ z, x = addInt y (smulInt (m : Int) z) :=
  ⟨_, C.residue_mem_words hm hx, exists_residue _ _⟩

theorem eq_of_words_mod {x y z : IntVec n} (hx : x ∈ C.words) (hy : y ∈ C.words)
    (he : x = addInt y (smulInt (m : Int) z)) : x = y := by
  have hh := congrArg (residue m) he
  rw [residue_add_multiple, C.residue_of_mem_words hx, C.residue_of_mem_words hy] at hh
  exact hh

theorem card_pos (hm : 0 < m) : 0 < C.card :=
  List.length_pos_of_mem (C.residue_mem_words hm C.zero_mem)

theorem words_subset {C D : ModCode m n} (h : C ≤ D) : C.words ⊆ D.words :=
  fun _ hx => D.mem_words.mpr ⟨h (C.mem_words.mp hx).1, (C.mem_words.mp hx).2⟩

theorem card_le {C D : ModCode m n} (h : C ≤ D) : C.card ≤ D.card :=
  C.words_nodup.length_le_of_subset (words_subset h)

theorem eq_of_le_of_card_le {C D : ModCode m n} (hm : 0 < m) (h : C ≤ D)
    (hc : D.card ≤ C.card) : C = D := by
  apply le_antisymm h
  intro x hx
  apply C.mem_residue.mp
  apply Classical.byContradiction
  intro hn
  have hnd : (residue m x :: C.words).Nodup :=
    List.nodup_cons.mpr ⟨fun hy => hn (C.mem_words.mp hy).1, C.words_nodup⟩
  have hs : residue m x :: C.words ⊆ D.words := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact D.residue_mem_words hm hx
    · exact words_subset h hy
  have hl := hnd.length_le_of_subset hs
  rw [List.length_cons] at hl
  unfold card at hc
  omega

end ModCode
end FJ.Combinatorics.PartialHadamards
