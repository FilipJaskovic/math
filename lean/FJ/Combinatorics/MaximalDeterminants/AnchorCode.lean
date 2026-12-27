import FJ.Combinatorics.MaximalDeterminants.AnchorSample

/-! A sampled column has a description using one sign per row group. -/

namespace FJ.MaxDet.Recovery.Grid

variable {α β γ η : Type} [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x y : Bits} {w : Rat} {k : Nat}

def colData (q : Grid α β γ η) (x : Bits) (j : β) :=
  q.G.map fun i => readSign q.cells x (i,q.col j)

theorem read_sign {δ : Type} [DecidableEq δ] (L : List δ) (x : Bits) (i : δ) :
    Sign (readSign L x i) := by
  induction L generalizing x with
  | nil => simp [readSign,Sign]
  | cons j L ih =>
    cases x with
    | nil => simp [readSign,Sign]
    | cons b x => rw [readSign]; split
                  · cases b <;> simp [Sign]
                  exact ih x

theorem colData_mem (q : Grid α β γ η) (x : Bits) (j : β) :
    q.colData x j ∈ words [-1,1] q.G.length := by
  apply mem_words.mpr
  refine ⟨List.length_map _,?_⟩
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  simpa [Sign,or_comm] using read_sign q.cells x (i,q.col j)

theorem Common.colData_eq (g : q.Common w) (hx : x.length = q.count) (hy : y.length = q.count)
    {j : β} (hj : j ∈ q.J) (e : q.colData x j = q.colData y j) :
    ∀ i ∈ q.I, q.S x i j = q.S y i j := by
  intro i hi
  by_cases f : i ∈ q.U ∨ j ∈ q.V
  · exact (g.fixed x y hx hy i (g.subI hi) j (g.subJ hj) f).2
  obtain ⟨u,v⟩ := not_or.mp f
  rw [(g.same x hx i (g.subI hi) u j (g.subJ hj) v).2,
    (g.same y hy i (g.subI hi) u j (g.subJ hj) v).2,pattern,pattern]
  have z : readSign q.cells x (q.row i,q.col j) = readSign q.cells y (q.row i,q.col j) :=
    List.map_inj_left.mp e _ (g.rows.all i hi)
  rw [z]

abbrev Record (β : Type) := List β × List (β × Rat) × List (List Rat)

def record (q : Grid α β γ η) (x : Bits) (v : Relabel q.J) (L : List β) : Record β :=
  (L,L.map v.label,L.map (q.colData x))

def records (J : List β) (g k : Nat) : List (Record β) :=
  pairs (words J (4*k)) (pairs (words (signed J) (4*k)) (words (words [-1,1] g) (4*k)))

def recordCount (n g k : Nat) := n^(4*k)*((n*2)^(4*k)*(2^g)^(4*k))

@[simp] theorem records_length (J : List β) (g k : Nat) :
    (records J g k).length = recordCount J.length g k := by simp [records,recordCount]

theorem record_mem (q : Grid α β γ η) (x : Bits) (v : Relabel q.J)
    {L : List β} (h : L ∈ words q.J (4*k)) :
    q.record x v L ∈ records q.J q.G.length k := by
  obtain ⟨e,s⟩ := mem_words.mp h
  unfold record records
  refine mem_pairs.mpr ⟨h,mem_pairs.mpr ⟨mem_words.mpr ⟨by simp [e],?_⟩,mem_words.mpr ⟨by simp [e],?_⟩⟩⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact v.mem (s hi)
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact colData_mem _ _ _

end FJ.MaxDet.Recovery.Grid
