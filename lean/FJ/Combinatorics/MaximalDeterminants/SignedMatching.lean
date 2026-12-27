import FJ.Combinatorics.MaximalDeterminants.ValencyOne

/-! Symmetric signed permutation matrices with no fixed points. -/

namespace FJ.MaxDet

variable {α β : Type} {I K : List α} {A : Matrix α α} {i k l : α}

structure Matching (I : List α) (A : Matrix α α) : Prop where
  symm : Symmetric A
  hollow : ∀ i ∈ I, A i i = 0
  partner : ∀ i ∈ I, ∃ k ∈ I, Sign (A i k) ∧ ∀ l ∈ I, l ≠ k → A i l = 0

theorem Sign.nz {a : Rat} (h : Sign a) : a ≠ 0 := by unfold Sign at h; grind

theorem Matching.elsewhere (g : Matching I A) (hi : i ∈ I) (e : A i k ≠ 0)
    (hk : k ∈ I) (hl : l ∈ I) (d : l ≠ k) : A i l = 0 := by
  obtain ⟨j,_,_,h⟩ := g.partner i hi
  have t : k = j := Classical.byContradiction fun z => e (h k hk z)
  exact h l hl (by grind)

theorem Matching.off (g : Matching I A) (hi : i ∈ I) (e : A i k ≠ 0) : i ≠ k := by
  intro t; subst k; exact e (g.hollow i hi)

variable [DecidableEq α]

theorem Matching.remaining (g : Matching I A) (hi : i ∈ I) (hk : k ∈ I)
    (e : A i k ≠ 0) : Matching (rest I [i,k]) A := by
  refine ⟨g.symm,fun _ hl => g.hollow _ (mem_rest.mp hl).1,?_⟩
  intro l hl
  obtain ⟨v,d⟩ := mem_rest.mp hl
  obtain ⟨u,hu,x,p⟩ := g.partner l v
  have a : u ≠ i := by
    intro w; subst u
    exact x.nz ((g.symm l i).trans (g.elsewhere hi e hk v (by simp at d; grind)))
  have b : u ≠ k := by
    intro w; subst u
    exact x.nz ((g.symm l k).trans (g.elsewhere hk (by rwa [g.symm k i]) hi v (by simp at d; grind)))
  exact ⟨u,by simp [hu,a,b],x,fun _ hr => p _ (mem_rest.mp hr).1⟩

theorem Matching.split (g : Matching I A) (d : I.Nodup) :
    ∃ (R : List α) (f : α → α), (R ++ R.map f).Perm I ∧ ∀ i ∈ R, Sign (A i (f i)) := by
  suffices v : ∀ m : Nat, ∀ I : List α, I.length ≤ m → Matching I A → I.Nodup →
      ∃ (R : List α) (f : α → α), (R ++ R.map f).Perm I ∧ ∀ i ∈ R, Sign (A i (f i)) from
    v I.length I (Nat.le_refl _) g d
  intro m
  induction m with
  | zero =>
    intro T h _ _
    have : T = [] := by simpa using h
    exact ⟨[],id,by simp [this]⟩
  | succ m ih =>
    intro T t p q
    by_cases v : T = []
    · exact ⟨[],id,by simp [v]⟩
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil T v
    obtain ⟨k,hk,e,_⟩ := p.partner i hi
    have r := p.off hi e.nz
    have h : (i::k::rest T [i,k]).Perm T :=
      rest_perm q (E := [i,k]) (by simp [r]) (by simp [hi,hk])
    have u := h.length_eq
    simp only [List.length_cons] at u
    obtain ⟨L,f,b,c⟩ := ih (rest T [i,k]) (by omega) (p.remaining hi hk e.nz) (q.filter _)
    have w (l : α) (hl : l ∈ L) : l ≠ i := by
      have := (mem_rest.mp (b.subset (List.mem_append_left _ hl))).2
      simp at this; grind
    let F (l : α) := if l = i then k else f l
    have s : L.map F = L.map f := List.map_congr_left fun l hl => if_neg (w l hl)
    refine ⟨i::L,F,?_,?_⟩
    · have h₁ : (L ++ k::L.map f).Perm (k::(L ++ L.map f)) := List.perm_middle
      rw [List.cons_append,List.map_cons,s,show F i = k by simp [F]]
      exact (List.Perm.cons i (h₁.trans (List.Perm.cons k b))).trans h
    intro l hl
    rcases List.mem_cons.mp hl with rfl|u
    · simpa [F] using e
    simpa [F,w l u] using c l u

namespace Band

variable [DecidableEq β] {J : List β} {H : Matrix α β} {n : Rat}

theorem Tight.cost_one (g : Tight I J H n) (hi : i ∈ I) : rowCost I (quarter J H n) i = 1 := by
  obtain ⟨a,y⟩ := g.regular
  have h := pointwise_eq (I := I)
    (f := rowCost I (quarter J H n)) (h := fun _ => a) (fun _ hk => y.row_le hk)
    (by rw [cost_sum,g.tight,total_const,g.rowSize,y.one,Rat.mul_one]) i hi
  exact h.trans y.one

theorem Tight.matching (g : Tight I J H n) : Matching I (quarter J H n) := by
  refine ⟨quarter_symm J H n,fun _ hi => g.quarter_zero hi,?_⟩
  intro i hi
  let A := quarter J H n
  have b : 0 < rowCost I A i := by unfold A; rw [g.cost_one hi]; decide
  obtain ⟨k,hk,e⟩ := cost_neighbor b
  have z := g.edge hi hk e
  refine ⟨k,hk,z,?_⟩
  intro l hl d
  have f := total_subset (K := [k,l]) (by simp [Ne.symm d]) (by simp [hk,hl])
    (I := I) (f := fun u => A i u * A i u) (fun _ _ => sq_nonneg _)
  have f₁ : total I (fun u => A i u * A i u) = 1 := g.cost_one hi
  rw [f₁,total_cons,total_cons,total_nil,show A i k * A i k = 1 from z.square] at f
  have v := sq_nonneg (A i l)
  have q : A i l * A i l = 0 := by grind
  exact (Rat.mul_eq_zero.mp q).elim id id

end Band
end FJ.MaxDet
