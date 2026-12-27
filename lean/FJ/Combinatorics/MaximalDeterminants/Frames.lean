import FJ.Combinatorics.MaximalDeterminants.Frobenius

/-! Orthogonalization, dimension and Bessel's inequality over the rationals.
We keep the lengths in all formulae to avoid adjoining square roots. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α}

def Perp (I : List α) (F : List (α → Rat)) (x : α → Rat) :=
  ∀ y ∈ F, dot I x y = 0

def Frame (I : List α) : List (α → Rat) → Prop
  | [] => True
  | y::F => 0 < dot I y y ∧ Perp I F y ∧ Frame I F

def shadow (I : List α) (x y : α → Rat) := dot I x y * dot I x y / dot I y y

theorem dot_congr {f g x y : α → Rat} (h : ∀ i ∈ I, f i = g i) (e : ∀ i ∈ I, x i = y i) :
    dot I f x = dot I g y := total_congr fun _ hi => by rw [h _ hi,e _ hi]

theorem dot_eq_zero {f : α → Rat} (h : ∀ i ∈ I, f i = 0) (g : α → Rat) :
    dot I f g = 0 := by
  rw [dot,total_congr (g := fun _ => 0) (fun i hi => by rw [h i hi,Rat.zero_mul])]
  simp

theorem dot_add (I : List α) (x y z : α → Rat) :
    dot I (fun i => x i + y i) z = dot I x z + dot I y z := by
  simp only [dot,Rat.add_mul,total_add]

theorem dot_sub (I : List α) (x y z : α → Rat) :
    dot I (fun i => x i - y i) z = dot I x z - dot I y z := by
  unfold dot; rw [← total_sub]; apply total_congr; intros; grind

theorem dot_smul (I : List α) (x y : α → Rat) (c : Rat) :
    dot I (fun i => c*x i) y = c*dot I x y := by
  simp only [dot,Rat.mul_assoc,mul_total]

theorem dot_pos {x : α → Rat} {i : α} (hi : i ∈ I) (p : x i ≠ 0) : 0 < dot I x x :=
  by have h := sq_pos p; have r := term_le_total (f := fun i => x i*x i) (fun _ _ => sq_nonneg _) hi; unfold dot; grind

theorem perp_append {F G : List (α → Rat)} {x : α → Rat} :
    Perp I (F++G) x ↔ Perp I F x ∧ Perp I G x := by
  simp only [Perp,List.mem_append]; grind

theorem perp_cons {F : List (α → Rat)} {x y : α → Rat} :
    Perp I (y::F) x ↔ dot I x y = 0 ∧ Perp I F x := by simp [Perp]

theorem Frame.pos {F : List (α → Rat)} (d : Frame I F) : ∀ y ∈ F, 0 < dot I y y := by
  induction F with
  | nil => simp
  | cons y F ih =>
    rw [Frame] at d
    exact List.forall_mem_cons.mpr ⟨d.1,ih d.2.2⟩

/-- The residual has the same inner products with the orthogonal complement. -/
theorem Frame.residual {F : List (α → Rat)} (d : Frame I F) (x : α → Rat) :
    ∃ z, Perp I F z ∧ dot I z z + total F (shadow I x) = dot I x x ∧
      ∀ v, Perp I F v → dot I v z = dot I v x := by
  induction F generalizing x with
  | nil => exact ⟨x,by simp [Perp],by rw [total_nil,Rat.add_zero],fun _ _ => rfl⟩
  | cons y F ih =>
    rw [Frame] at d
    let a := dot I x y / dot I y y
    let w := fun i => x i - a*y i
    have e (u : α → Rat) : dot I w u = dot I x u - a * dot I y u := by
      unfold w; rw [dot_sub,dot_smul]
    have b : a * dot I y y = dot I x y := Rat.div_mul_cancel (Rat.ne_of_gt d.1)
    have c : dot I w y = 0 := by rw [e,b]; grind
    obtain ⟨z,h,j,k⟩ := ih d.2.2 w
    refine ⟨z,perp_cons.mpr ⟨?_,h⟩,?_,?_⟩
    · rw [dot_comm,k y d.2.1,dot_comm,c]
    · have r : total F (shadow I x) = total F (shadow I w) := by
        apply total_congr
        intro u hu
        unfold shadow
        rw [e,d.2.1 u hu]; grind
      have l : dot I w w = dot I x x - shadow I x y := by
        rw [e,dot_comm I x w,e,dot_comm I y w,c,dot_comm I y x]
        unfold shadow a; grind
      rw [total_cons,r]; rw [l] at j; grind
    · intro v hv
      obtain ⟨p,q⟩ := perp_cons.mp hv
      rw [k v q,dot_comm,e,dot_comm I y v,p,dot_comm I x v]; grind

theorem Frame.bessel {F : List (α → Rat)} (d : Frame I F) (x : α → Rat) :
    total F (shadow I x) ≤ dot I x x := by
  obtain ⟨z,_,e,_⟩ := d.residual x
  have := dot_nonneg I z
  grind

theorem orthogonalize (I : List α) (F : List (α → Rat)) :
    ∃ G, Frame I G ∧ G.length ≤ F.length ∧ ∀ x, Perp I G x ↔ Perp I F x := by
  induction F with
  | nil => exact ⟨[],trivial,Nat.le_refl _,fun _ => Iff.rfl⟩
  | cons y F ih =>
    obtain ⟨G,d,l,t⟩ := ih
    obtain ⟨z,h,_,k⟩ := d.residual y
    by_cases b : dot I z z = 0
    · refine ⟨G,d,by simp; omega,?_⟩
      intro x
      rw [perp_cons,← t]
      exact ⟨fun hx => ⟨by rw [← k x hx,dot_comm,dot_eq_zero (dot_zero b)],hx⟩,And.right⟩
    · refine ⟨z::G,?_,by simpa using l,?_⟩
      · rw [Frame]; exact ⟨by have := dot_nonneg I z; grind,h,d⟩
      intro x
      rw [perp_cons,perp_cons,← t]
      exact ⟨fun ⟨u,v⟩ => ⟨(k x v).symm.trans u,v⟩,fun ⟨u,v⟩ => ⟨(k x v).trans u,v⟩⟩

theorem dimension_le [DecidableEq α] (d : I.Nodup) {F : List (α → Rat)}
    (h : ∀ x, Perp I F x → dot I x x = 0) : I.length ≤ F.length := by
  obtain ⟨G,g,l,t⟩ := orthogonalize I F
  have e (i : α) (hi : i ∈ I) : total G (shadow I (δ i)) = 1 := by
    obtain ⟨z,p,r,_⟩ := g.residual (δ i)
    rwa [h z ((t z).mp p),Rat.zero_add,dot,total_δ d hi,δ_self] at r
  have a (x : α → Rat) (hx : x ∈ G) : total I (fun i => shadow I (δ i) x) = 1 := by
    rw [total_congr (g := fun i => x i*x i*(dot I x x)⁻¹)
      (fun i hi => by unfold shadow; rw [show dot I (δ i) x = x i from total_δ d hi _,Rat.div_def]),
      total_mul]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (g.pos x hx))
  have eq := total_comm I G (fun i x => shadow I (δ i) x)
  rw [total_congr e,total_congr a,total_const,total_const,Rat.mul_one,Rat.mul_one] at eq
  exact Nat.le_trans (Rat.natCast_le_natCast.mp (by rw [eq]; exact Rat.le_refl)) l

end FJ.MaxDet
