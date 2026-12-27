import FJ.Combinatorics.PartialHadamards.OuterData

/-!
# Outer subgroups and column normalization

Membership in the modular span may be checked one summand at a time.
Retaining the local rows preserves the given normalization.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N) {δ : IntVec (N*q)}
variable {B C : Fin N → ModCode p (q+1)}

theorem combine_as_linComb (δ : IntVec (N*q)) (f : Fin N → IntVec (q+1)) :
    D.combine δ f = linCombInt (ones N) (fun i => D.embed δ i (f i)) := by
  funext k
  simp [combine, linCombInt, ones]

theorem lattice_subgroup (δ : IntVec (N*q)) {P : Fin N → IntVec (q+1) → Prop}
    (hP : ∀ i, IsIntSubgroup (P i)) : IsIntSubgroup (D.lattice δ P) where
  zero_mem := by
    refine ⟨fun _ => zeroInt _, fun i => (hP i).zero_mem, ?_⟩
    funext k
    exact sumFinInt_zero _ (fun i => by rw [D.embed_zero]; rfl)
  add_mem := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun i => addInt (f i) (g i), fun i => (hP i).add_mem (hf i) (hg i),
      D.combine_add δ f g⟩
  neg_mem := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun i => negInt (f i), fun i => (hP i).neg_mem (hf i), D.combine_neg δ f⟩

theorem image_subgroup (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) :
    IsIntSubgroup (D.image δ B) :=
  D.lattice_subgroup δ (fun i => (B i).K_subgroup)

theorem code_le {G : ModCode (p*(q*u)) (N*q)}
    (h : ∀ i f, (C i).K f → D.embed δ i f ∈ G) : D.code δ C ≤ G := by
  apply ModCode.span_le
  rintro _ ⟨f, hf, rfl⟩
  rw [D.combine_as_linComb]
  exact G.linComb_mem _ _ (fun i => h i _ (hf i))

theorem embed_mem_code (δ : IntVec (N*q)) {i : Fin N} {f : IntVec (q+1)}
    (hf : (B i).K f) : D.embed δ i f ∈ D.code δ B :=
  ModCode.mem_span _ (D.embed_mem δ hf)

theorem phi_parity (i : Fin N) {f : IntVec (q+1)} (hf : ConstParity f)
    (k : Fin (N*q)) : D.phi i f k % 2 = f 0 % 2 := by
  have := hf (innerIndex k).succ 0
  rcases D.complementary i (outerIndex k) with ⟨h | h, he⟩ | ⟨h, he | he⟩ <;>
    simp [phi, h, he] <;> omega

theorem embed_parity (hs : IsSign δ) (i : Fin N) {f : IntVec (q+1)} (hf : ConstParity f)
    (k : Fin (N*q)) : D.embed δ i f k % 2 = f 0 % 2 := by
  have := D.phi_parity i hf k
  rcases hs k with h | h <;> simp [embed, flipColumns, h] <;> omega

theorem combine_parity (hs : IsSign δ) {f : Fin N → IntVec (q+1)}
    (hf : ∀ i, ConstParity (f i)) : ConstParity (D.combine δ f) := by
  intro k l
  exact sum_mod_two (fun i => (D.embed_parity hs i (hf i) k).trans (D.embed_parity hs i (hf i) l).symm)

theorem K_of_retains {E F : ModCode p (q+1)} (hr : rows E ⊆ rows F)
    {f : IntVec (q+1)} (hf : E.K f) (hs : IsSign f) : F.K f := by
  have hrow : IsRow E f := ⟨hf.1, hs, Or.inl hf.2.1⟩
  refine ⟨?_, hf.2⟩
  rcases hrow.mem_rows_or_neg with h | h
  · exact (mem_rows.mp (hr h)).1.1
  · have hh := F.neg_mem (mem_rows.mp (hr h)).1.1
    rwa [show negInt (negInt f) = f by funext i; simp [negInt]] at hh

theorem Valid.of_retains {D : OuterDesign q u N} (hB : D.Valid δ B)
    (hC : ∀ i, (C i).IsCode) (hr : ∀ i, rows (B i) ⊆ rows (C i)) : D.Valid δ C := by
  obtain ⟨i, f, hf, hs, he⟩ := hB.normalization
  exact ⟨hB.sizes, hC, i, f, K_of_retains (hr i) hf hs, hs, he⟩

end FJ.Combinatorics.PartialHadamards.OuterDesign
