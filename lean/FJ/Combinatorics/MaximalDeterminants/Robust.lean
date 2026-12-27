import FJ.Combinatorics.MaximalDeterminants.Packing

/-! The finite conclusions for the centre, the Hamming ball, and every
retained submatrix. Only rational bounds and targets are needed. -/

namespace FJ.MaxDet.Recovery

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β]
  {I : List α} {J : List β} {H S : Matrix α β} {n K t b w : Rat} {h a M : Nat}

def Protected (I : List α) (J : List β) (S : Matrix α β) (K t : Rat) : Prop :=
  ∀ (R E : List α) (C L : List β) (X : Matrix α β) (k : Rat) (B : Nat),
    (R++E).Perm I → (C++L).Perm J → 1 ≤ k → k ≤ K →
    1000000000000*(k+E.length)*k ≤ I.length → 0 < C.length →
    (B : Rat) ≤ k*I.length → k*I.length < B+1 →
    16*I.length*(t*t)*C.length ≤ leftAfter R.length C.length B * leftAfter R.length C.length B →
    (∀ i ∈ R, ∀ j ∈ C, Integral (X i j)) → energy R C (subM X S) ≤ k*I.length →
    ∀ (D : α → Rat) (W : List α) (z : Rat), 16*W.length ≤ I.length →
      0 ≤ z → z ≤ 2*t → (∀ i ∈ R, i ∉ W → D i ≤ I.length+2*t-z) →
      I.length*(z*z)/4 ≤ gramError R C X D

structure Robust (I : List α) (J : List β) (S : Matrix α β) (K t b : Rat) : Prop where
  ambient : Ambient I J S I.length b
  small : deficit I J S*(I.length*(I.length : Rat)) ≤ 2*(b*b)
  localLoss : ∀ X, Signs X I J → 4*hamming I J X S ≤ K*I.length → t*t ≤ 4*I.length*deficit I J X
  rows : Protected I J S K t
  columns : Protected J I (transpose S) K t

omit [DecidableEq β] in
theorem Ambient.small_deficit (g : Ambient I J S n b) (p : 10000*b ≤ n) :
    deficit I J S*(n*n) ≤ 2*(b*b) := by
  have pos := g.pos
  have v := Rat.natCast_pos.mp (show 0 < (J.length : Rat) by rw [g.col_size]; exact pos)
  have f := normalized_energy I J S v
  rw [g.col_size] at f
  have h := g.error
  have b := mul_mono (by have := g.nn; grind) (by have := g.nn; grind) p p
  have z : energy I I (normalizedError J S) ≤ 1/16 :=
    Rat.le_of_mul_le_mul_right (by have := sq_nonneg n; grind) (Rat.mul_pos pos pos)
  have := Rat.mul_le_mul_of_nonneg_right (g.signs.deficit_small g.rows v z) (sq_nonneg n)
  grind

namespace Grid

variable [DecidableEq γ] [DecidableEq η] {q : Grid α β γ η} {x : Bits}

theorem Valid.protected (g : q.Valid w b) (s : Scale q.n w b K t a h M) (l : t ≤ q.gap)
    (hx : x.length = q.count) (p : q.Good a h M x) :
    Protected q.I q.J (q.S x) K t := by
  intro R E C L X k B rows cols bgt le sparse width fl cap size int cost D W z rare lo hi diag
  have e : q.Allowed x b K t R E C L X k :=
    ⟨⟨⟨g.approx x hx,rows,cols⟩,int,cost,bgt,sparse⟩,le,width,B,fl,cap,size⟩
  have f := Rat.natCast_le_natCast.mpr rare
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at f
  exact g.barrier hx p s l e D W f lo hi diag

theorem Valid.robust (g : q.Valid w b) (s : Scale q.n w b K t a h M) (l : t ≤ q.gap)
    (v : 1 ≤ K) (z : 1000000000000*K*K ≤ q.n) (hx : x.length = q.count)
    (p : q.BothGood a h M x) : Robust q.I q.J (q.S x) K t b := by
  have e : q.turn.n = q.n := g.square.symm
  have f : q.turn.N = q.N := g.full.symm
  refine ⟨g.approx x hx,(g.approx x hx).small_deficit s.accurate,?_,g.protected s l hx p.1,?_⟩
  · intro X u d
    rw [hamming_count] at d
    exact g.local_deficit hx p.1 s l v z u d
  exact g.transposed.protected (by rw [e]; exact s) (by unfold gap; rw [f,e]; exact l)
    (hx.trans (List.length_map _).symm) p.2

end Grid
end FJ.MaxDet.Recovery
