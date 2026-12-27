import FJ.Combinatorics.MaximalDeterminants.GridDistance

/-! A finite greedy packing on the sign cube. -/

namespace FJ.MaxDet

theorem cube_packing {n : Nat} {good : Bits → Prop} {close : Bits → Bits → Prop}
    {a b : Rat} (e : cube n (fun x => tick (¬good x)) ≤ a)
    (u : ∀ x : Bits, x.length = n → good x → cube n (fun y => tick (close x y)) ≤ b)
    (p : 0 ≤ b) (m : Nat) (s : a+m*b < 1) :
    ∃ L : List Bits, L.length = m ∧ (∀ x ∈ L, x.length = n ∧ good x) ∧
      L.Pairwise (fun x y => ¬close x y) := by
  induction m with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ m ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat] at s
    obtain ⟨L,h,t,v⟩ := ih (by grind)
    let Q := fun y => ∃ x ∈ L, close x y
    have d := (bitsDraw n).union L (fun y x => close x y) (p := Q) (fun _ _ h => h)
      (fun x hx => u x (t x hx).1 (t x hx).2)
    change cube n (fun y => tick (Q y)) ≤ L.length*b at d
    rw [h] at d
    have f : (bitsDraw n).avg (fun y => tick (¬ good y)+tick (Q y)) < 1 := by
      change cube n _ < _
      rw [cube_add]; grind
    obtain ⟨y,hy,r⟩ := (bitsDraw n).witness f
    have g : good y := Classical.byContradiction fun c => by
      rw [tick_yes c] at r; have := tick_nn (p := Q y); grind
    have z : ¬Q y := fun c => by
      rw [tick_yes c] at r; have := tick_nn (p := ¬ good y); grind
    change y.length = n at hy
    exact ⟨L++[y],by simp [h],by simp; grind,
      List.pairwise_append.mpr ⟨v,by simp,by simp; unfold Q at z; grind⟩⟩

namespace Recovery.Grid

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {x : Bits} {w b u : Rat} {H : Matrix α β} {k : Nat}

def price (q : Grid α β γ η) (k : Nat) : Rat :=
  (q.codes k).length*(5/6 : Rat)^q.count

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq η] in
theorem price_eq (q : Grid α β γ η) (k : Nat) :
    q.price k = recordCount q.J.length q.G.length k *
      (recordCount q.I.length q.K.length k : Rat) * (5/6 : Rat)^q.count := by
  rw [price,codes,length_pairs,records_length,records_length,Rat.natCast_mul]

theorem Valid.near_mass (g : q.Valid w b) (d : q.Large) (a : 3*b ≤ q.n)
    (s : Enough q.n k) (p : 0 < u) (l : 528*u ≤ q.count) (A : Ambient q.I q.J H q.n b) :
    cube q.count (fun y => tick (Nearby q.I q.J (q.S y) H u)) ≤ q.price k := by
  refine (bitsDraw q.count).union (q.codes k) (q.Covers H k u) (fun _ _ t => g.cover A a s p t) ?_
  intro z _
  apply ball_mass
  intro x hx ex y hy ey
  have v := g.diameter s.1 hx hy ex ey
  have t := Rat.le_trans (g.distance d hx hy) v
  have c := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt A.pos)
  exact Rat.le_of_mul_le_mul_left (by grind) A.pos

end Recovery.Grid
end FJ.MaxDet
