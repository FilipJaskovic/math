import FJ.Combinatorics.MaximalDeterminants.FiniteLists

/-! A bounded alphabet for integral rows of bounded total squared cost.
Repeated occurrences of a sampled position are harmless. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I : List α} {M : Nat} {f : α → Rat}

def alphabet (M : Nat) : List Rat :=
  (List.range (M+1)).map (fun i : Nat => (i : Rat)) ++ (List.range (M+1)).map (fun i : Nat => -(i : Rat))

@[simp] theorem alphabet_length (M : Nat) : (alphabet M).length = 2*(M+1) := by
  simp [alphabet]; omega

theorem alphabet_mem {x : Rat} (h : Integral x) (t : x*x ≤ M) : x ∈ alphabet M := by
  have p := int_square x h
  have u := Rat.le_trans p.1 t
  have v := Rat.le_trans p.2 t
  obtain ⟨i,rfl⟩ := h
  have j := Rat.intCast_le_intCast.mp (show (i : Rat) ≤ ((M : Int) : Rat) by simpa)
  have k := Rat.intCast_le_intCast.mp (show ((-i : Int) : Rat) ≤ ((M : Int) : Rat) by simpa)
  by_cases a : 0 ≤ i
  · have g : (i.toNat : Int) = i := by omega
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by
      rw [← Rat.intCast_natCast,g]⟩)
  have g : ((-i).toNat : Int) = -i := by omega
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(-i).toNat,List.mem_range.mpr (by omega),by
    have := congrArg (fun z : Int => (z : Rat)) g
    simp only [Rat.intCast_natCast,Rat.intCast_neg] at this; grind⟩)

def symbols (I : List α) (M : Nat) := none :: (pairs I (alphabet M)).map some

@[simp] theorem symbol_length (I : List α) (M : Nat) :
    (symbols I M).length = I.length*(2*(M+1))+1 := by simp [symbols]

noncomputable def readValue (D : List (Option (α × Rat))) (i : α) : Rat := by
  classical
  exact if h : ∃ t, some (i,t) ∈ D then Classical.choose h else 0

def sparseList (I : List α) (f : α → Rat) (M : Nat) :=
  let L := I.filter (fun i => decide (f i ≠ 0))
  L.map (fun i => some (i,f i)) ++ List.replicate (M-L.length) none

theorem sparse_some {i : α} {x : Rat} :
    some (i,x) ∈ sparseList I f M ↔ i ∈ I ∧ f i ≠ 0 ∧ f i = x := by
  simp [sparseList,List.mem_replicate,and_assoc]; grind

theorem read_sparse [DecidableEq α] (I : List α) (f : α → Rat) (M : Nat) (i : α) :
    readValue (sparseList I f M) i = if i ∈ I then f i else 0 := by
  classical
  unfold readValue
  split
  next h =>
    obtain ⟨p,_,u⟩ := sparse_some.mp (Classical.choose_spec h)
    rw [if_pos p,u]
  next h =>
    split
    next t =>
      by_cases e : f i = 0
      · exact e.symm
      exact False.elim (h ⟨f i,sparse_some.mpr ⟨t,e,rfl⟩⟩)
    rfl

theorem sparse_word {K : List α} (z : ∀ i ∈ I, Integral (f i))
    (s : dot I f f ≤ M) (u : I ⊆ K) : sparseList I f M ∈ words (symbols K M) M := by
  have t := Rat.natCast_le_natCast.mp (Rat.le_trans (changes_count z) s)
  rw [mem_words]
  constructor
  · simp only [sparseList,List.length_append,List.length_map,List.length_replicate]; omega
  intro y hy
  cases y with
  | none => simp [symbols]
  | some p =>
    obtain ⟨i,x⟩ := p
    obtain ⟨a,_,rfl⟩ := sparse_some.mp hy
    have b := alphabet_mem (z _ a) (Rat.le_trans
      (term_le_total (f := fun i => f i*f i) (fun _ _ => sq_nonneg _) a) s)
    simp [symbols,u a,b]

end FJ.MaxDet.Recovery
