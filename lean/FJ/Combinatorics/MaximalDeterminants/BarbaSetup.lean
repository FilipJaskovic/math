import FJ.Combinatorics.MaximalDeterminants.RankOneStability
import FJ.Combinatorics.MaximalDeterminants.Erasure

/-! Simultaneous normalization in class one. The parameter v is the actual
order, and the loss uses the square of the determinant. -/

namespace FJ.MaxDet.Barba

variable {α β : Type} {I : List α} {J : List β} {W : Matrix α β}
  {v L : Rat} {n : Nat}

def sizeBound (v : Rat) (m : Nat) := (v-1)^m*(1+v/(v-1))

def Loss (I : List α) (J : List β) (W : Matrix α β) (v L : Rat) :=
  LogLE (sizeBound v I.length/(minor W I J*minor W I J)) (L/v)

structure Shape (I : List α) (J : List β) (W : Matrix α β) (v : Rat) : Prop where
  rows : I.Nodup
  cols : J.Nodup
  equal : I.length = J.length
  size : (J.length : Rat) = v
  large : 1 < v
  signs : Signs W I J
  mod4 : ∀ i ∈ I, ∀ j ∈ I, ModFour (gram J W i j) 1
  mod4' : ∀ i ∈ J, ∀ j ∈ J, ModFour (gram I (transpose W) i j) 1

theorem Shape.transposed (g : Shape I J W v) : Shape J I (transpose W) v :=
  ⟨g.cols,g.rows,g.equal.symm,by rw [g.equal,g.size],g.large,g.signs.transposed,g.mod4',g.mod4⟩

theorem Shape.row_size (g : Shape I J W v) : (I.length : Rat) = v := by rw [g.equal,g.size]

theorem Shape.pos (g : Shape I J W v) : 0 < v := by have := g.large; grind

theorem Loss.transposed (h : Loss I J W v L) (e : I.length = J.length) :
    Loss J I (transpose W) v L := by
  unfold Loss at *
  rw [minor_transpose,← e]; exact h

theorem normalized (d : I.Nodup) (e : J.Nodup) (p : 0 < n) (l : I.length = J.length)
    (s : J.length = 4*n+1) (g : Signs W I J) :
    Shape I J (normalizeBoth I J W) (I.length : Rat) := by
  have a : J.length%2 = 1 := by omega
  have b : I.length%2 = 1 := by omega
  refine ⟨d,e,l,by rw [l],by rw [l,size_cast s]; have := base_pos p; simp; grind,g.both,?_,?_⟩
  · intro i hi j hj
    exact gram_mod_four g.both s hi hj ((g.both_rows a hi).trans (g.both_rows a hj).symm)
  intro i hi j hj
  rw [both_transpose]
  exact gram_mod_four g.transposed.both (l.trans s) hi hj
    ((g.transposed.both_rows b hi).trans (g.transposed.both_rows b hj).symm)

theorem loss_normalized (g : Signs W I J) (s : I.length = 4*n+1)
    (l : LogLE (BarbaValue n/(minor W I J*minor W I J)) (L/I.length)) :
    Loss I J (normalizeBoth I J W) I.length L := by
  have b : sizeBound I.length I.length = BarbaValue n := by
    unfold sizeBound BarbaValue ratio
    rw [size_cast s,s]
    simp only [Rat.natCast_ofNat]
    rw [show base n+1-1 = base n by grind]
  unfold Loss; rw [g.det_both,b]; exact l

variable [DecidableEq α]

def deviation (J : List β) (W : Matrix α β) (v : Rat) :=
  fun i j => gram J W i j-(v-1)*δ i j

def err (J : List β) (W : Matrix α β) (v : Rat) :=
  fun i j => (deviation J W v i j - 1)/4

theorem err_eq (J : List β) (W : Matrix α β) (v : Rat) (i j : α) :
    gram J W i j = (v-1)*δ i j + 1 + 4*err J W v i j := by
  unfold err deviation; grind

theorem err_symm (J : List β) (W : Matrix α β) (v : Rat) : Symmetric (err J W v) := by
  intro i j
  unfold err deviation
  rw [gram_symm J W i j,δ_symm i j]

theorem Shape.zero (g : Shape I J W v) {i : α} (hi : i ∈ I) : err J W v i i = 0 := by
  rw [err,deviation,g.signs.diag hi,δ_self,g.size]; grind

theorem Shape.integral (g : Shape I J W v) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    Integral (err J W v i j) := by
  by_cases a : i = j
  · subst j; rw [g.zero hi]; exact ⟨0,by simp⟩
  obtain ⟨z,t⟩ := g.mod4 i hi j hj
  refine ⟨z,?_⟩
  rw [err,deviation,δ_zero a,t]; grind

end FJ.MaxDet.Barba
