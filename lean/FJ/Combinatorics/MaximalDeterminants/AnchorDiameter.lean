import FJ.Combinatorics.MaximalDeterminants.AnchorComparison

/-! No decoding rule or tie-breaking is needed. A common pair of records
implies a bound on the diameter of all corresponding matrices. -/

namespace FJ.MaxDet.Recovery

variable {α β γ η : Type} {I : List α} {J : List β} {H S T : Matrix α β}
  {r r' : Relabel I} {c c' : Relabel J} {w b u : Rat} {k : Nat}

def Nearby (I : List α) (J : List β) (S H : Matrix α β) (u : Rat) :=
  ∃ (r : Relabel I) (c : Relabel J), hamming I J S (aligned H r c) ≤ I.length*u

theorem hamming_aligned (H : Matrix α β) (r r' : Relabel I) (c c' : Relabel J) :
    hamming I J (aligned H r c) (aligned H r' c') ≤
      J.length*dist I r.label r'.label + I.length*dist J c.label c'.label := by
  have t (i j) : tick (aligned H r c i j ≠ aligned H r' c' i j) ≤
      tick (r.label i ≠ r'.label i) + tick (c.label j ≠ c'.label j) := by
    refine Rat.le_trans ?_ tick_union
    unfold aligned imageRows srow tick
    split <;> split <;> grind
  have v := total_mono (l := I) fun i _ => total_mono (l := J) fun j _ => t i j
  simp only [total_add,total_const,mul_total] at v
  exact v

namespace Grid

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x y : Bits}

def Covers (q : Grid α β γ η) (H : Matrix α β) (k : Nat) (u : Rat)
    (x : Bits) (z : Record β × Record α) :=
  ∃ (r : Relabel q.I) (c : Relabel q.J), hamming q.I q.J (q.S x) (aligned H r c) ≤ q.n*u ∧
    q.Witness x H r c k u z.1 ∧ q.turn.Witness x (transpose H) c r k u z.2

def codes (q : Grid α β γ η) (k : Nat) :=
  pairs (records q.J q.G.length k) (records q.I q.K.length k)

theorem Valid.cover (g : q.Valid w b) (A : Ambient q.I q.J H q.n b)
    (a : 3*b ≤ q.n) (s : Enough q.n k) (p : 0 < u) (d : Nearby q.I q.J (q.S x) H u) :
    ∃ z ∈ q.codes k, q.Covers H k u x z := by
  obtain ⟨r,c,h⟩ := d
  obtain ⟨l,hl,e⟩ := witness_record q x r c A a s p h
  have n : q.turn.n = q.n := g.square.symm
  have t : hamming q.J q.I (q.turn.S x) (aligned (transpose H) c r) ≤ q.turn.n*u := by
    change hamming q.J q.I (transpose (q.S x)) _ ≤ _
    rw [← aligned_transpose,hamming_transpose,n]; exact h
  obtain ⟨m,hm,f⟩ := witness_record q.turn x c r (by rw [n]; exact A.transposed)
    (by rw [n]; exact a) (by rw [n]; exact s) p t
  exact ⟨(l,m),mem_pairs.mpr ⟨hl,hm⟩,r,c,h,e,f⟩

theorem Valid.diameter (g : q.Valid w b) (s : 0 < k) (a : x.length = q.count) (d : y.length = q.count)
    {z : Record β × Record α} (e : q.Covers H k u x z) (f : q.Covers H k u y z) :
    hamming q.I q.J (q.S x) (q.S y) ≤ 66*q.n*u := by
  obtain ⟨r,c,t,l,m⟩ := e
  obtain ⟨r',c',v,l',m'⟩ := f
  have y₁ := g.toCommon.compare a d l l' s
  have h : q.turn.count = q.count := List.length_map _
  have y₂ := g.transposed.toCommon.compare (a.trans h.symm) (d.trans h.symm) m m' s
  change dist q.J c.label c'.label ≤ _ at y₂
  have h₁ := Rat.mul_le_mul_of_nonneg_left y₁ (show 0 ≤ (q.J.length : Rat) from Rat.natCast_nonneg)
  have h₂ := Rat.mul_le_mul_of_nonneg_left y₂ (show 0 ≤ (q.I.length : Rat) from Rat.natCast_nonneg)
  have h₃ := hamming_aligned H r r' c c'
  have := hamming_triangle q.I q.J (q.S x) (aligned H r c) (q.S y)
  have := hamming_triangle q.I q.J (aligned H r c) (aligned H r' c') (q.S y)
  rw [hamming_symm] at v
  rw [← g.square] at h₁ h₃
  unfold n at *; grind

end Grid
end FJ.MaxDet.Recovery
