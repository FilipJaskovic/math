import FJ.CodingTheory.BinaryShadows.Characters

/-!
## The Gram-rank refinement

A restriction can cost at most two units of Gram rank. In the case
where the numerical estimate is too tight to absorb this loss, the
pivot splits off an entire punctured subspace. Such a block of dimension
at least three contributes no Gram rank.
-/
namespace FJ.BinaryShadows

open Classical
noncomputable section

variable {n : Nat} {V U : Code n} {a : Word n → Int}

theorem gramRank_simplexSigns {Us : List (Code n)} (hL : ∀ U ∈ Us, Linear U)
    (hd : dim (sumSubList Us) = (Us.map dim).sum)
    (hp : ∀ U ∈ Us, 2 ≤ dim U) (mu : Word n) :
    gramRank (simplexSigns Us mu) = 2 * (Us.map dim).count 2 := by
  induction Us with
  | nil =>
    have h := gramRank_le (linear_sumSubList hL)
      (fun u hu => simplexSupport_sub hL u ((simplexSigns_ne_zero [] mu u).mp hu))
    rw [hd] at h
    simpa using h
  | cons U Us ih =>
    have hU := hL U List.mem_cons_self
    have hUs : ∀ W ∈ Us, Linear W := fun W hW => hL W (List.mem_cons_of_mem U hW)
    obtain ⟨hdisj, htail⟩ := sumSubList_direct_head U Us hU hUs (by simpa using hd)
    have hU' := hp U List.mem_cons_self
    have hs : ∀ u, simplexSigns [U] mu u ≠ 0 → U u :=
      fun u hu => by simp [simplexSupport] at hu; exact hu.1
    have ha : ∀ u, U u → u ≠ zero n → simplexSigns [U] mu u % 2 = 1 := by
      intro u hu hu0
      simp only [simplexSigns, if_pos (show simplexSupport [U] u from
        ⟨U, List.mem_cons_self, hu, hu0⟩)]
      cases dot mu u <;> decide
    rw [gramRank_direct hU (linear_sumSubList hUs) hdisj (simplexSigns_cons hUs hdisj mu) hs
      (fun u hu => simplexSupport_sub hUs u ((simplexSigns_ne_zero _ _ _).mp hu)),
      ih hUs htail (fun W hW => hp W (List.mem_cons_of_mem U hW))]
    by_cases h : dim U = 2
    · rw [gramRank_uniform_two hU h hs ha]
      simp [h]; omega
    · rw [gramRank_uniform_ge_three (z := 1) hU (by omega) hs ha]
      simp [h]

private theorem gram_cost (ds : List Nat) (hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 4) :
    8 * ds.sum + 2 * (2 * ds.count 2) =
      (ds.map fun d => 2 ^ d - 1).sum + 17 * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨h, ht⟩ := List.forall_mem_cons.mp hd
    have := ih ht
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl <;>
      simp <;> omega

/-- A split factor contributes at most two to the Gram rank, and can
contribute only in dimension two. -/
private theorem SimplexFactor.gram_bound (h : SimplexFactor a V U)
    (hpar : ∃ z : Int, ∀ u, U u → u ≠ zero n → a u % 2 = z % 2) (hd : 2 ≤ dim U) :
    gramRank a ≤ gramRank (offBlock a U) + 2 ∧
    (3 ≤ dim U → gramRank a = gramRank (offBlock a U)) := by
  have hs : ∀ u, onBlock a U u ≠ 0 → U u := fun u hu =>
    Classical.byContradiction fun hn => hu (by simp [onBlock, hn])
  have he := gramRank_direct h.linear (remainingSpace_linear _ _) h.disjoint
    (a := a) (b := onBlock a U) (c := offBlock a U)
    (fun u => by by_cases hu : U u <;> simp [onBlock, offBlock, hu]) hs
    (fun u hu => .mem ((offBlock_ne_zero _ _ _).mp hu))
  by_cases h₂ : dim U = 2
  · have := gramRank_le h.linear hs
    omega
  · obtain ⟨z, hz⟩ := hpar
    have h₃ := gramRank_uniform_ge_three (z := z) h.linear (by omega) hs (by
      intro u hu hu0
      simpa [onBlock, hu] using hz u hu hu0)
    omega

private theorem gram_induction {V : Code n} (hV : Linear V) (a : Word n → Int) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam, -(E : Int) ≤ charSum a lam) :
    8 * dim V + 2 * gramRank a ≤ card (fun x => a x ≠ 0) + 17 * E ∧
    (8 * dim V + 2 * gramRank a = card (fun x => a x ≠ 0) + 17 * E →
      SignedSimplexSum (fun d => 2 ≤ d ∧ d ≤ 4) E V a) := by
  have hAV : ∀ u, a u ≠ 0 → V u := fun u hu => (hspan u).mpr (.mem hu)
  by_cases hpos : 0 < dim V
  case neg =>
    have := gramRank_le hV hAV
    refine ⟨by omega, fun h => ?_⟩
    have hzero : E = 0 := by omega
    subst E
    exact SignedSimplexSum.empty hV ha0 hspan (by omega)
  obtain ⟨V', a', d, hV', ha'0, _, hspan', hdim', hd1, hE1, hcard', hE', hgram, halt⟩ :=
    excess_step hV a ha0 hAV hspan hE hpos
  have hlt : dim V' < dim V := by omega
  -- In the first two alternatives even the largest possible rank loss
  -- leaves strict slack.
  have hstrict : d = 1 ∨ card (fun u => a' u ≠ 0) + 1 + 4 * (2 ^ (d - 1) - 1) ≤
      card (fun u => a u ≠ 0) →
      8 * dim V + 2 * gramRank a < card (fun u => a u ≠ 0) + 17 * E := by
    intro hor
    have ih := (gram_induction hV' a' ha'0 hspan' hE').1
    rcases hor with rfl | h
    · omega
    · have hline : 2 * (d - 1) ≤ (2 ^ (d - 1) - 1) + 1 := (simplex_line 1 _).1
      omega
  rcases halt with h | h | ⟨U, hU, hdim, hd, hfull, hpar, hdisj, hsum⟩
  · have := hstrict (.inl h)
    exact ⟨by omega, fun he => by omega⟩
  · have := hstrict (.inr h)
    exact ⟨by omega, fun he => by omega⟩
  have h : SimplexFactor a V U := ⟨hU, hfull, hdisj, hsum⟩
  have hrank := h.rank
  have hcnt := h.count ha0
  have hg := h.gram_bound hpar (by omega)
  have he : ∀ lam, -((E - 1 + 1 : Nat) : Int) ≤ charSum a lam := by
    rwa [Nat.sub_add_cancel hE1]
  have hw : dim (remainingSpace a U) < dim V := by omega
  obtain ⟨ih, iht⟩ := gram_induction (remainingSpace_linear a U) (offBlock a U)
    (by simp [offBlock, ha0]) (offBlock_span _ _) (h.bound_tail ha0 (by omega) he)
  have hlocal : 8 * dim U + 2 * gramRank a ≤ (2 ^ dim U - 1) + 17 + 2 * gramRank (offBlock a U) ∧
      (8 * dim U + 2 * gramRank a = (2 ^ dim U - 1) + 17 + 2 * gramRank (offBlock a U) →
       dim U ≤ 4) := by
    by_cases h2 : dim U = 2
    · rw [h2]; omega
    · have hzero := hg.2 (by omega)
      have := pow2_linear_bound (dim U)
      exact ⟨by omega, fun heq => by
        have h34 := pow2_linear_eq (d := dim U) (by omega)
        omega⟩
  refine ⟨by omega, fun heq => ?_⟩
  have hallowed : 2 ≤ dim U ∧ dim U ≤ 4 := ⟨by omega, hlocal.2 (by omega)⟩
  have ht := iht (by omega)
  have hh := h.prepend ha0 he (allowed := fun d => 2 ≤ d ∧ d ≤ 4)
    (by omega) hallowed ht
  rwa [Nat.sub_add_cancel hE1] at hh
termination_by dim V

/-- The signed support inequality including the binary Gram rank. -/
theorem excess_gram (hV : Linear V) (a : Word n → Int) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u)
    {E : Nat} (hE : ∀ lam, -(E : Int) ≤ charSum a lam) :
    8 * dim V + 2 * gramRank a ≤ card (fun u => a u ≠ 0) + 17 * E :=
  (gram_induction hV a ha0 hspan hE).1

/-- Equality holds exactly for the signed direct sums with dimensions
two, three and four. The excess is necessarily attained. -/
theorem excess_gram_eq_iff (hV : Linear V) (a : Word n → Int) (ha0 : a (zero n) = 0)
    (hspan : ∀ u, V u ↔ span (fun x => a x ≠ 0) u) {E : Nat} :
    ((∀ lam, -(E : Int) ≤ charSum a lam) ∧
      8 * dim V + 2 * gramRank a = card (fun u => a u ≠ 0) + 17 * E) ↔
      SignedSimplexSum (fun d => 2 ≤ d ∧ d ≤ 4) E V a := by
  constructor
  · exact fun h => (gram_induction hV a ha0 hspan h.1).2 h.2
  · intro h
    refine ⟨(h.minimum (by omega)).1, ?_⟩
    obtain ⟨Us, mu, rfl, hL, rfl, hd, rfl⟩ := h
    have hlin : ∀ U ∈ Us, Linear U := fun U hU => (hL U hU).1
    have hcost := gram_cost (Us.map dim) (by
      intro d hmem
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hmem
      exact (hL U hU).2)
    rw [gramRank_simplexSigns hlin hd.symm (fun U hU => (hL U hU).2.1),
      card_eq (simplexSigns_ne_zero Us mu), card_simplexSupport hlin hd.symm]
    rwa [List.length_map, hd] at hcost

end
end FJ.BinaryShadows
