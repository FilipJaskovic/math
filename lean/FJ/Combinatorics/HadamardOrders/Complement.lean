import FJ.Combinatorics.HadamardOrders.Words

namespace Skew
variable {α : Type} [Index α] [DecidableEq α] {v n q a : Nat}

theorem square_sum {U V : Mat α} (e : Anti U V) :
    (U+V)*(U+V) = U*U + V*V := by
  unfold Anti at e
  rw [add_mul,mul_add,mul_add,e]
  ext; simp only [add_at,neg_at]; omega

theorem shift_energy (T : Mat α) (e : Comm T Tᵀ) :
    C ⊗ T * (C ⊗ T)ᵀ + (C ⊗ T)ᵀ * (C ⊗ T) = (32 •ₘ 1) ⊗ (T * Tᵀ) := by
  unfold Comm at e
  rw [tr_tensor,tensor_mul,tensor_mul,← e,← add_tensor,C_norm]

theorem plus_energy (T : Mat α) (e : Comm T Tᵀ) :
    plus T * plus T = (32 •ₘ 1) ⊗ (T * Tᵀ) := by
  have g := congrArg tr (shift_nil T)
  rw [tr_mul,tr_zero] at g
  rw [← shift_energy T e]
  unfold plus
  simp only [add_mul,mul_add,g,shift_nil,zero_add,add_zero]
  ext; simp only [add_at]; omega

theorem minus_energy (T : Mat α) (e : Comm T Tᵀ) :
    minus T * minus T = -((32 •ₘ 1) ⊗ (T * Tᵀ)) := by
  have g := congrArg tr (shift_nil T)
  rw [tr_mul,tr_zero] at g
  rw [← shift_energy T e]
  unfold minus
  simp only [add_mul,mul_add,mul_neg,neg_mul,g,shift_nil]
  ext; simp; omega

/-- Effect on the previous square, with z = -2 or 2. -/
def update (z : Int) (A X : Mat α) : Mat (F × α) :=
  (16 •ₘ 1) ⊗ (A + z •ₘ X)

theorem one_update {A X : Mat α} {u w : Int} (z : Int)
    (e : A = u •ₘ 1) (g : X = w •ₘ 1) :
    update z A X = (16*(u+z*w)) •ₘ 1 := by
  have p : A + z •ₘ X = (u+z*w) •ₘ 1 := by
    rw [e,g]; ext; simp only [scale_at,add_at]; grind
  rw [update,p,scales]

theorem two_updates {A X Y : Mat α} {u w : Int} (z : Int) (e : A = u •ₘ 1)
    (g : X + Y = w •ₘ 1) :
    update z (update z A X) ((16 •ₘ 1) ⊗ Y) = (16*(16*(u+z*w))) •ₘ 1 := by
  have p : update z A X + z •ₘ ((16 •ₘ 1) ⊗ Y) = update z A (X+Y) := by
    ext; simp only [update,add_at,scale_at,tensor_at]; grind
  rw [update,p,one_update z e g,scales]

namespace Words
variable (S : Words v n q α) {U V : Mat (Fin v)}

structure Balanced : Prop where
  bb : Square S.b (-2*q*16^n)
  dd : Square S.d ((1+2*q)*16^n)

theorem normal (e : Circ U) : Comm (S.lift U) (S.lift U)ᵀ := by
  rw [S.lt]; exact S.ll e e.transpose

theorem step_b (r : Run q a U) (h : 2*(q+a)<v) :
    (S.step r h).b * (S.step r h).b =
      update (-2) (S.b * S.b) (S.lift U * (S.lift U)ᵀ) := by
  obtain ⟨f,g⟩ := S.newMC S.bl r.circ
  change S.nextB U * S.nextB U = _
  rw [nextB,square_sum (show Anti _ (minus (S.lift U)) from f.add g.neg),tensor_mul,M_sq,minus_energy _ (S.normal r.circ)]
  ext; simp only [update,add_at,scale_at,tensor_at,neg_at]; grind

theorem step_d (r : Run q a U) (h : 2*(q+a)<v) :
    (S.step r h).d * (S.step r h).d =
      update 2 (S.d * S.d) (S.lift U * (S.lift U)ᵀ) := by
  obtain ⟨f,g⟩ := S.newMC S.dl r.circ
  change S.nextD U * S.nextD U = _
  rw [nextD,square_sum (show Anti _ (plus (S.lift U)) from f.add g),tensor_mul,M_sq,plus_energy _ (S.normal r.circ)]
  ext; simp only [update,add_at,scale_at,tensor_at]; grind

theorem single (e : S.Balanced) (r : Run q 1 U) (h : 2*(q+1)<v)
    (g : U * Uᵀ = 1) : (S.step r h).Balanced := by
  have p := S.gram U 0 1 (by rw [g,zero_mul,add_zero]; ext; simp)
  rw [S.zero,zero_mul,add_zero] at p
  constructor
  · unfold Square
    rw [step_b,one_update _ e.bb p]; congr 1; simp [Int.pow_succ]; grind
  · unfold Square
    rw [step_d,one_update _ e.dd p]; congr 1; simp [Int.pow_succ]; grind

theorem pair (e : S.Balanced) (r : Run q a U) (t : Run (q+a) a V)
    (h : 2*(q+a+a) < v) (g : U * Uᵀ + V * Vᵀ = (2*(a:Int)) •ₘ 1) :
    ((S.step r (by omega)).step t h).Balanced := by
  have p := S.gram U V _ g
  have m : (S.step r (by omega)).lift V * ((S.step r (by omega)).lift V)ᵀ =
      (16 •ₘ 1) ⊗ (S.lift V * (S.lift V)ᵀ) := by
    change (R ⊗ S.lift V) * (R ⊗ S.lift V)ᵀ = _
    rw [tr_tensor,tensor_mul,R_tr,R_sq]
  constructor
  · unfold Square
    rw [step_b,step_b,m,two_updates _ e.bb p]; congr 1; simp [Int.pow_succ]; grind
  · unfold Square
    rw [step_d,step_d,m,two_updates _ e.dd p]; congr 1; simp [Int.pow_succ]; grind

theorem extract_pair (e : S.Balanced) (f : v = 2*q+1) : Amicable (16^n*v) := by
  rw [← S.card]
  apply extract (S.k + S.b) S.d
  · rw [tr_add,S.kt,S.bt]; ext; simp; omega
  · exact S.dt
  · apply State.recast (S.kk.add e.bb S.kb)
    rw [S.card,f]; simp; grind
  · apply State.recast e.dd
    rw [S.card,f]; simp; grind
  · exact (S.kd.swap.add S.bd.swap).swap
  · intro i j
    apply On.change ((S.sk i j).add (S.sb i j) (by grind))
    have := near_all f (S.pos i) (S.pos j)
    grind
  · intro i j; exact (S.sd i j).1 (near_all f _ _)

end Words
end Skew
