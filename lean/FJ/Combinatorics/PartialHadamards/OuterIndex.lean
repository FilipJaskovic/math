import FJ.Combinatorics.PartialHadamards.OuterDual
import FJ.Combinatorics.PartialHadamards.SignsIndex

/-!
# Multiplicativity of the relative index

Form all tuples of local coset representatives. Two tuples in this list
are separated in a local coordinate, hence the embedding separates their
global cosets. This applies to any two families of sum-zero subgroups.
-/
namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

private def prepend {n N : Nat} (x : IntVec n) (f : Fin N → IntVec n) :
    Fin (N+1) → IntVec n := Fin.cases x f

private theorem product_transversal {n N : Nat} {P Q : Fin N → IntVec n → Prop}
    {k : Fin N → Nat} (hI : ∀ i, IndexEq (P i) (Q i) (k i)) :
    ∃ r : List (Fin N → IntVec n), r.length = ((List.finRange N).map k).prod ∧
      (∀ f ∈ r, ∀ i, P i (f i)) ∧
      r.Pairwise (fun f g => ¬ ∀ i, Q i (subInt (f i) (g i))) ∧
      ∀ f : Fin N → IntVec n, (∀ i, P i (f i)) → ∃ g ∈ r, ∀ i, Q i (subInt (f i) (g i)) := by
  induction N with
  | zero =>
    refine ⟨[Fin.elim0], by simp, fun _ _ i => Fin.elim0 i,
      List.pairwise_singleton _ _, fun _ _ => ⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    obtain ⟨l, hl, hP, hp, hc⟩ := hI 0
    obtain ⟨r, hr, hR, hq, hd⟩ := ih (P := fun i => P i.succ)
      (Q := fun i => Q i.succ) (k := fun i => k i.succ) (fun i => hI i.succ)
    refine ⟨l.flatMap fun x => r.map (prepend x), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_flatMap, List.length_map, List.finRange_succ, List.map_cons,
        List.map_map, List.prod_cons]
      rw [show (l.map fun _ => r.length) = List.replicate l.length r.length
        from List.map_const, List.sum_replicate_nat, hl, hr]
      rfl
    · intro f hf i
      obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      cases i using Fin.cases with
      | zero => exact hP x hx
      | succ i => exact hR g hg i
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun x _ => List.pairwise_map.mpr ?_, ?_⟩
      · exact hq.imp fun hn he => hn fun i => he i.succ
      · apply hp.imp
        intro x y hxy f hf g hg he
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
        exact hxy (he 0)
    · intro f hf
      obtain ⟨x, hx, hx'⟩ := hc (f 0) (hf 0)
      obtain ⟨g, hg, hg'⟩ := hd (fun i => f i.succ) (fun i => hf i.succ)
      refine ⟨prepend x g, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hx'
      | succ i => exact hg' i

variable {p q u N : Nat} (D : OuterDesign q u N) {δ : IntVec (N*q)}

theorem lattice_index (h : OuterParameters p q u N) (hs : IsSign δ)
    {P Q : Fin N → IntVec (q+1) → Prop}
    (hp : ∀ i x, P i x → sumFinInt x = 0) (hq : ∀ i x, Q i x → sumFinInt x = 0)
    {k : Fin N → Nat} (hI : ∀ i, IndexEq (P i) (Q i) (k i)) :
    IndexEq (D.lattice δ P) (D.lattice δ Q) ((List.finRange N).map k).prod := by
  obtain ⟨r, hr, hP, hQ, hc⟩ := product_transversal hI
  refine ⟨r.map (D.combine δ), by rw [List.length_map, hr], ?_, List.pairwise_map.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact ⟨f, hP f hf, rfl⟩
  · apply hQ.imp_of_mem
    intro f g hf hg hn he
    rw [← D.combine_sub] at he
    apply hn
    refine (D.combine_mem_lattice h hs hq ?_).mp he
    intro i
    unfold subInt
    rw [sumFinInt_sub, hp i _ (hP f hf i), hp i _ (hP g hg i), Int.sub_zero]
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hc f hf
    exact ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, _, hfg, D.combine_sub δ f g⟩

theorem Valid.index_eq {D : OuterDesign q u N} {B C : Fin N → ModCode p (q+1)}
    (hB : D.Valid δ B) (hC : D.Valid δ C) :
    (D.code δ B).index (D.code δ C) =
      ((List.finRange N).map fun i => (B i).index (C i)).prod := by
  have h := hB.sizes
  have hI := hB.isCode.index_L h.global_width h.m_ge h.m_odd (D.code δ C)
  rw [hB.L_eq, hC.L_eq] at hI
  apply IndexEq.unique (D.image_subgroup δ C) hI
  exact D.lattice_index h hB.sign (P := fun i => (B i).K) (Q := fun i => (C i).K)
    (fun _ _ hx => hx.2.1) (fun _ _ hx => hx.2.1)
    (fun i => (hB.localCode i).index_K h.width h.p_ge h.p_odd (C i))

end FJ.Combinatorics.PartialHadamards.OuterDesign
