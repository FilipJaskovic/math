import FJ.Combinatorics.MaximalDeterminants.Completion

/-! Parseval identities for one and two missing sign rows. -/

namespace FJ.MaxDet

open Design

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β}
  {x y z : β → Rat}

def prepend (H : Matrix α β) (x : β → Rat) : Matrix (Option α) β
  | none => x
  | some i => H i

theorem Perpendicular.prepend (_p : Perpendicular I J H x) (q : Perpendicular I J H y)
    (e : dot J x y = 0) : Perpendicular (extend I) J (FJ.MaxDet.prepend H x) y :=
  ⟨q.1,by rintro (_|i) hi; exact e; exact q.2 i (vertex_mem.mp hi)⟩

variable [DecidableEq α]

theorem Hadamard.prepend (g : Hadamard I J H) (p : Perpendicular I J H x) :
    Hadamard (extend I) J (FJ.MaxDet.prepend H x) := by
  constructor
  · rintro (_|i) hi
    · exact p.1
    exact g.1 i (vertex_mem.mp hi)
  rintro (_|i) hi (_|k) hk <;> simp only [gram_at,FJ.MaxDet.prepend]
  · rw [p.size,δ_self,Rat.mul_one]
  · rw [dot_comm,p.2 k (vertex_mem.mp hk),δ_zero (by simp),Rat.mul_zero]
  · rw [p.2 i (vertex_mem.mp hi),δ_zero (by simp),Rat.mul_zero]
  rw [← gram_at,g.2 i (vertex_mem.mp hi) k (vertex_mem.mp hk)]
  simp [δ]

variable [DecidableEq β]

theorem Hadamard.parseval (g : Hadamard I J H) (d : I.Nodup) (e : J.Nodup)
    (l : I.length = J.length) (p : 0 < J.length) (s : ∀ j ∈ J, Sign (z j)) :
    total I (fun i => dot J (H i) z * dot J (H i) z) = J.length * (J.length : Rat) := by
  have v := (g.transposed d e l p).2.gain e z
  have b : dot J z z = J.length := by
    rw [dot,total_congr (g := fun _ => 1) (fun j hj => (s j hj).square),total_const,Rat.mul_one]
  rw [b,l] at v
  exact v

theorem Hadamard.parseval_one (g : Hadamard I J H) (d : I.Nodup) (e : J.Nodup)
    (l : I.length+1 = J.length) (s : ∀ j ∈ J, Sign (z j)) (u : Perpendicular I J H x) :
    dot J x z * dot J x z + total I (fun i => dot J (H i) z * dot J (H i) z) =
      J.length * (J.length : Rat) := by
  have f := (g.prepend u).parseval (extend_unique d) e (by simpa) (by omega) s
  rw [total_extend] at f
  exact f

theorem Hadamard.parseval_two (g : Hadamard I J H) (d : I.Nodup) (e : J.Nodup)
    (l : I.length+2 = J.length) (s : ∀ j ∈ J, Sign (z j))
    (u : Perpendicular I J H x) (v : Perpendicular I J H y) (t : dot J x y = 0) :
    dot J y z * dot J y z + (dot J x z * dot J x z +
        total I (fun i => dot J (H i) z * dot J (H i) z)) = J.length * (J.length : Rat) := by
  have f := (g.prepend u).parseval_one (extend_unique d) e
    (by rw [length_extend]; omega) s (u.prepend v t)
  rw [total_extend] at f
  exact f

end FJ.MaxDet
