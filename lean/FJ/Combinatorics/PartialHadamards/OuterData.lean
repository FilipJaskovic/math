import FJ.Combinatorics.PartialHadamards.OuterBasic
import FJ.Combinatorics.PartialHadamards.DesignIndex
import FJ.Combinatorics.PartialHadamards.CodeRowsBasic
import FJ.Combinatorics.PartialHadamards.SignsCongruences

/-!
# Coordinates for orthogonal sums of local codes

The local coordinate at infinity is 0 and the finite coordinates are
indexed by `Fin q` via successor. Global coordinates have the fixed order
`pairIndex j z` of the blocks. No primality or coprimality is required.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- Arithmetic conditions for local width `q+1` and global width `N*q`. -/
structure OuterParameters (p q u N : Nat) : Prop where
  width : q+1 = 4*p
  p_ge : 3 ≤ p
  p_odd : p%2 = 1
  u_pos : 0 < u
  u_odd : u%2 = 1
  order : N = (q+1)*u

variable {p q u N : Nat}

namespace OuterParameters

variable (h : OuterParameters p q u N)

include h

theorem q_pos : 0 < q := by have := h.width; have := h.p_ge; omega
theorem b_pos : 0 < q*u := Nat.mul_pos h.q_pos h.u_pos

theorem m_ge : 3 ≤ p*(q*u) :=
  Nat.le_trans h.p_ge (Nat.le_mul_of_pos_right _ h.b_pos)

theorem m_odd : p*(q*u)%2 = 1 := by
  have hq : q%2 = 1 := by have := h.width; omega
  rw [Nat.mul_mod, Nat.mul_mod q u, h.p_odd, h.u_odd, hq]

theorem size : N*q = (q+1)*(q*u) := by
  rw [h.order, Nat.mul_assoc, Nat.mul_comm u q]

theorem size_int : ((N*q : Nat) : Int) = ((q+1 : Nat) : Int) * ((q*u : Nat) : Int) := by
  rw [h.size, Int.natCast_mul]

theorem global_width : N*q = 4*(p*(q*u)) := by
  rw [h.size, h.width, Nat.mul_assoc]

theorem n_pos : 0 < N*q := by have := h.global_width; have := h.m_ge; omega

end OuterParameters

namespace OuterDesign

variable (D : OuterDesign q u N)

/-- The map Φ before the common column sign change. -/
def phi (i : Fin N) (f : IntVec (q+1)) : IntVec (N*q) :=
  fun k => D.X i (outerIndex k) * f 0 - D.Y i (outerIndex k) * f (innerIndex k).succ

/-- The embedding into the chosen column normalization. -/
def embed (δ : IntVec (N*q)) (i : Fin N) (f : IntVec (q+1)) : IntVec (N*q) :=
  flipColumns δ (D.phi i f)

/-- Add the local vectors in integer coordinates, before taking residues. -/
def combine (δ : IntVec (N*q)) (f : Fin N → IntVec (q+1)) : IntVec (N*q) :=
  fun k => sumFinInt fun i => D.embed δ i (f i) k

/-- The image of a prescribed collection of local subgroups. -/
def lattice (δ : IntVec (N*q)) (P : Fin N → IntVec (q+1) → Prop) (x : IntVec (N*q)) : Prop :=
  ∃ f, (∀ i, P i (f i)) ∧ D.combine δ f = x

def image (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) : IntVec (N*q) → Prop :=
  D.lattice δ (fun i => (B i).K)

/-- The code of the outer sum, reduced modulo `p*(q*u)`. -/
def code (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) : ModCode (p*(q*u)) (N*q) :=
  ModCode.span _ (D.image δ B)

/-- A family with a common normalization coming from a balanced local sign. -/
structure Valid (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) : Prop where
  sizes : OuterParameters p q u N
  localCode : ∀ i, (B i).IsCode
  normalization : ∃ i f, (B i).K f ∧ IsSign f ∧ D.phi i f = δ

variable {δ : IntVec (N*q)} {f g : IntVec (q+1)} {B : Fin N → ModCode p (q+1)}

theorem phi_coord (i j : Fin N) (z : Fin q) (f : IntVec (q+1)) :
    D.phi i f (pairIndex j z) = D.X i j * f 0 - D.Y i j * f z.succ := by
  simp [phi]

theorem embed_coord (δ : IntVec (N*q)) (i j : Fin N) (z : Fin q) (f : IntVec (q+1)) :
    D.embed δ i f (pairIndex j z) = δ (pairIndex j z) * (D.X i j * f 0 - D.Y i j * f z.succ) := by
  rw [embed, flipColumns, D.phi_coord]

theorem phi_sign (i : Fin N) (hf : IsSign f) : IsSign (D.phi i f) := by
  intro k
  rcases D.complementary i (outerIndex k) with ⟨h | h, he⟩ | ⟨h, he | he⟩ <;>
    simp [phi, h, he] <;> first | exact hf _ | have := hf (innerIndex k).succ; have := hf 0; omega

theorem embed_sign (hs : IsSign δ) (i : Fin N) (hf : IsSign f) : IsSign (D.embed δ i f) :=
  hs.flipColumns (D.phi_sign i hf)

theorem Valid.sign {D : OuterDesign q u N} (hB : D.Valid δ B) : IsSign δ := by
  obtain ⟨i, f, _, hf, rfl⟩ := hB.normalization
  exact D.phi_sign i hf

theorem embed_zero (δ : IntVec (N*q)) (i : Fin N) : D.embed δ i (zeroInt _) = zeroInt _ := by
  funext k
  simp [embed, flipColumns, phi, zeroInt]

theorem embed_add (δ : IntVec (N*q)) (i : Fin N) (f g : IntVec (q+1)) :
    D.embed δ i (addInt f g) = addInt (D.embed δ i f) (D.embed δ i g) := by
  funext k
  simp only [embed, flipColumns, phi, addInt]
  grind

theorem embed_sub (δ : IntVec (N*q)) (i : Fin N) (f g : IntVec (q+1)) :
    D.embed δ i (subInt f g) = subInt (D.embed δ i f) (D.embed δ i g) := by
  funext k
  simp only [embed, flipColumns, phi, subInt]
  grind

theorem embed_smul (δ : IntVec (N*q)) (i : Fin N) (c : Int) (f : IntVec (q+1)) :
    D.embed δ i (smulInt c f) = smulInt c (D.embed δ i f) := by
  funext k
  simp only [embed, flipColumns, phi, smulInt]
  grind

theorem embed_neg (δ : IntVec (N*q)) (i : Fin N) (f : IntVec (q+1)) :
    D.embed δ i (negInt f) = negInt (D.embed δ i f) := by
  funext k
  simp only [embed, flipColumns, phi, negInt]
  grind

theorem combine_add (δ : IntVec (N*q)) (f g : Fin N → IntVec (q+1)) :
    D.combine δ (fun i => addInt (f i) (g i)) = addInt (D.combine δ f) (D.combine δ g) := by
  funext k; simp only [combine, D.embed_add, addInt, sumFinInt_add]

theorem combine_sub (δ : IntVec (N*q)) (f g : Fin N → IntVec (q+1)) :
    D.combine δ (fun i => subInt (f i) (g i)) = subInt (D.combine δ f) (D.combine δ g) := by
  funext k; simp only [combine, D.embed_sub, subInt, sumFinInt_sub]

theorem combine_smul (δ : IntVec (N*q)) (c : Int) (f : Fin N → IntVec (q+1)) :
    D.combine δ (fun i => smulInt c (f i)) = smulInt c (D.combine δ f) := by
  funext k; simp only [combine, D.embed_smul, smulInt, sumFinInt_mul_left]

theorem combine_neg (δ : IntVec (N*q)) (f : Fin N → IntVec (q+1)) :
    D.combine δ (fun i => negInt (f i)) = negInt (D.combine δ f) := by
  funext k; simp only [combine, D.embed_neg, negInt, sumFinInt_neg]

theorem combine_single (δ : IntVec (N*q)) (i : Fin N) (f : IntVec (q+1)) :
    D.combine δ (fun j => if j = i then f else zeroInt _) = D.embed δ i f := by
  funext k
  apply Eq.trans _ (sumFinInt_single i (fun j => D.embed δ j f k))
  apply sumFinInt_congr
  intro j
  by_cases h : j = i <;> simp [h, D.embed_zero, zeroInt]

theorem embed_mem (δ : IntVec (N*q)) {i : Fin N} (hf : (B i).K f) :
    D.image δ B (D.embed δ i f) := by
  refine ⟨fun j => if j = i then f else zeroInt _, ?_, D.combine_single δ i f⟩
  intro j
  by_cases h : j = i
  · subst j; simpa using hf
  · simpa [h] using (B j).K_subgroup.zero_mem

theorem Valid.ones {D : OuterDesign q u N} (hB : D.Valid δ B) : D.image δ B (ones _) := by
  obtain ⟨i, f, hf, hs, rfl⟩ := hB.normalization
  have hm := D.embed_mem (D.phi i f) hf
  rw [embed, flipColumns_self (D.phi_sign i hs)] at hm
  exact hm

end OuterDesign
end FJ.Combinatorics.PartialHadamards
