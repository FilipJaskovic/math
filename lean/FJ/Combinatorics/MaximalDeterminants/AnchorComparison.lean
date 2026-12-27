import FJ.Combinatorics.MaximalDeterminants.AnchorCode

/-! Two matrices with the same record must agree on most signed labels. -/

namespace FJ.MaxDet.Recovery.Grid

variable {α β γ η : Type} [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x y : Bits} {w u : Rat} {k : Nat}
  {H : Matrix α β} {r r' : Relabel q.I} {c c' : Relabel q.J}
  {L P : List β} {z : Record β}

structure Witness (q : Grid α β γ η) (x : Bits) (H : Matrix α β)
    (r : Relabel q.I) (c : Relabel q.J) (k : Nat) (u : Rat) (z : Record β) : Prop where
  word : z.1 ∈ words q.J (4*k)
  code : q.record x c z.1 = z
  distinct : Distinguishes q.I H c z.1 k
  close : hamming q.I z.1 (q.S x) (aligned H r c) ≤ 16*k*u

theorem Common.sample_dist (g : q.Common w) (a : x.length = q.count) (b : y.length = q.count)
    (l : q.Witness x H r c k u z) (m : q.Witness y H r' c' k u z)
    (i : α) (hi : i ∈ q.I) :
    dist z.1 (q.S y i) (aligned H r' c' i) = dist z.1 (q.S x i) (imageRows H c (r'.label i)) := by
  have t := l.code.trans m.code.symm
  simp only [record,Prod.mk.injEq,true_and] at t
  apply total_congr
  intro j hj
  have v := g.colData_eq a b ((mem_words.mp l.word).2 hj) (List.map_inj_left.mp t.2 j hj) i hi
  rw [v,aligned,imageRows,imageRows,List.map_inj_left.mp t.1 j hj]

theorem Common.compare (g : q.Common w) (a : x.length = q.count) (b : y.length = q.count)
    (l : q.Witness x H r c k u z) (m : q.Witness y H r' c' k u z) (p : 0 < k) :
    dist q.I r.label r'.label ≤ 32*u := by
  have h (i : α) (hi : i ∈ q.I) :
      k*tick (r.label i ≠ r'.label i) ≤
      dist z.1 (q.S x i) (aligned H r c i) + dist z.1 (q.S y i) (aligned H r' c' i) := by
    by_cases v : r.label i ≠ r'.label i
    · rw [tick_yes v,Rat.mul_one,g.sample_dist a b l m i hi,dist_symm z.1 (q.S x i)]
      exact Rat.le_trans (l.distinct _ (r.mem hi) _ (r'.mem hi) v)
        (dist_triangle z.1 _ (q.S x i) _)
    rw [tick_no v,Rat.mul_zero]
    exact Rat.add_nonneg (dist_nn _ _ _) (dist_nn _ _ _)
  have e := total_mono h
  rw [mul_total,total_add] at e
  change k*dist q.I r.label r'.label ≤
    hamming q.I z.1 (q.S x) (aligned H r c)+hamming q.I z.1 (q.S y) (aligned H r' c') at e
  exact Rat.le_of_mul_le_mul_left (by have := l.close; have := m.close; grind) (Rat.natCast_pos.mpr p)

variable [DecidableEq α] {b : Rat}

theorem witness_record (q : Grid α β γ η) (x : Bits) (r : Relabel q.I) (c : Relabel q.J)
    (g : Ambient q.I q.J H q.n b) (a : 3*b ≤ q.n) (s : Enough q.n k)
    (p : 0 < u) (d : hamming q.I q.J (q.S x) (aligned H r c) ≤ q.n*u) :
    ∃ z ∈ records q.J q.G.length k, q.Witness x H r c k u z := by
  obtain ⟨L,h,t,v⟩ := g.anchors a c s p d
  exact ⟨q.record x c L,q.record_mem x c h,h,rfl,t,v⟩

end FJ.MaxDet.Recovery.Grid
