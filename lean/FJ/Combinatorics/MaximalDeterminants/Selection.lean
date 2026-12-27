import FJ.Combinatorics.MaximalDeterminants.Slices

/-! Separating the distinguished column from a constant-product selection. -/

namespace FJ.MaxDet.Design

variable {α : Type}

abbrev Item (α : Type) := Bool × Side α
def block (v : Item α) := v.2.1
def indexOf (v : Item α) := v.2.2
def direction (v : Item α) := pm v.1
def strip (K : List (Column α)) := K.filterMap id

@[simp] theorem strip_mem {K : List (Column α)} {v : Item α} : v ∈ strip K ↔ some v ∈ K := by
  simp [strip]

theorem strip_uniq {K : List (Column α)} (d : K.Nodup) : (strip K).Nodup := by
  refine List.Pairwise.filterMap id ?_ d
  intro a b g i h j u n
  exact g (h.trans ((congrArg some n).trans u.symm))

theorem strip_length {K : List (Column α)} (d : K.Nodup) :
    K.length = (strip K).length ∨ K.length = (strip K).length+1 := by
  have t : K ⊆ extend (strip K) := by
    rintro (_|i) hi
    · exact star_mem _
    exact vertex_mem.mpr (strip_mem.mpr hi)
  have a := subset_length t d
  rw [length_extend] at a
  have b := List.length_filterMap_le (id : Column α → Column α) K
  unfold strip at *; omega

theorem strip_prod (K : List (Column α)) (f : Column α → Rat) :
    prod K f = f none ^ (K.length - (strip K).length) * prod (strip K) (fun v => f (some v)) := by
  unfold strip
  induction K with
  | nil => simp only [List.filterMap_nil,List.length_nil,Nat.sub_zero,Rat.pow_zero,prod_nil,Rat.one_mul]
  | cons x K ih =>
    cases x with
    | none =>
      have t := List.length_filterMap_le (id : Column α → Column α) K
      rw [List.filterMap_cons_none (by rfl),prod_cons,ih,List.length_cons,
        show K.length+1-(K.filterMap id).length = K.length-(K.filterMap id).length+1 by omega,
        Rat.pow_succ]
      grind
    | some i =>
      change f (some i)*prod K f = f none^(K.length+1-((K.filterMap id).length+1)) *
        (f (some i)*prod (K.filterMap id) (fun v => f (some v)))
      rw [ih,Nat.add_sub_add_right]; grind

variable [DecidableEq α]

def bottomValue (B : Matrix α α) (b c : Option α) (v : Item α) :=
  matrix B (.inr (b,c)) (some v)
def topValue (B : Matrix α α) (j y : α) (v : Item α) :=
  upper B (j,y) v.2

structure Selection (I : List α) (B : Matrix α α) (T : List (Item α)) (s : Rat) : Prop where
  uniq : T.Nodup
  inside : ∀ v ∈ T, block v ∈ extend I ∧ indexOf v ∈ I
  sign : Sign s
  bottom : ∀ b ∈ extend I, ∀ c ∈ extend I, prod T (bottomValue B b c) = s
  top : ∀ j ∈ I, ∀ y ∈ I, ∀ z ∈ I, prod T (topValue B j y) = prod T (topValue B j z)

theorem from_cut {I : List α} {B : Matrix α α} {K : List (Column α)} {s : Rat} {n : Nat}
    (h : Cut (transpose (matrix B)) (columns I) (rows I) K n s) (g : Sign s) :
    Selection I B (strip K) s := by
  obtain ⟨d,a,_,p⟩ := h
  refine ⟨strip_uniq d,fun _ hv => mem_pairs.mp (mem_pairs.mp
    (vertex_mem.mp (a (strip_mem.mp hv)))).2,g,?_,?_⟩
  · intro b hb c hc
    have e := p (.inr (b,c)) (mem_right.mpr (mem_pairs.mpr ⟨hb,hc⟩))
    rw [strip_prod] at e
    have f (m : Nat) : (1:Rat)^m = 1 := by induction m <;> simp [Rat.pow_succ, *]
    simp only [transpose,matrix,f,Rat.one_mul] at e
    exact e
  intro j hj y hy z hz
  have r := p (.inl (j,y)) (mem_left.mpr (mem_pairs.mpr ⟨hj,hy⟩))
  have t := p (.inl (j,z)) (mem_left.mpr (mem_pairs.mpr ⟨hj,hz⟩))
  rw [strip_prod] at r t
  simp only [transpose,matrix] at r t
  exact signs_cancel (x := (-1)^(K.length-(strip K).length)) (by rw [neg_pow]; unfold Sign; split <;> simp)
    (r.trans t.symm)

end FJ.MaxDet.Design
