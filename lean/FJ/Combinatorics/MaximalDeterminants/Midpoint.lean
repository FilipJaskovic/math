import FJ.Combinatorics.MaximalDeterminants.Monomial

/-! Any two sign rows with the same product have a common orthogonal
sign row in even length. This gives a short additive construction. -/

namespace FJ.MaxDet

variable {α β : Type}

theorem even_balanced {I : List α} (d : I.Nodup) (h : I.length%2 = 0) :
    ∃ f : α → Rat, (∀ i ∈ I, Sign (f i)) ∧ total I f = 0 := by
  classical
  let k := I.length/2
  let L := I.take k
  let R := I.drop k
  let f := fun i => if i ∈ L then (1 : Rat) else -1
  have t : L++R = I := List.take_append_drop _ _
  have s : (L++R).Nodup := t ▸ d
  have z : L.length = R.length := by simp [L,R,k]; omega
  refine ⟨f,fun _ _ => by unfold f; split <;> simp [Sign],?_⟩
  have g : ∀ i ∈ R, f i = -1 := fun i hi => if_neg (fun e => (List.nodup_append.mp s).2.2 i e i hi rfl)
  rw [← t,total_append,total_congr (l := L) (g := fun _ => 1) (fun _ hi => if_pos hi),
    total_congr g,total_const,total_const,z]
  grind

theorem congruent_products {I : List α} {x y : α → Rat} (h : ∀ i ∈ I, Sign (x i))
    (g : ∀ i ∈ I, Sign (y i)) (e : prod I x = prod I y) :
    ∃ z : Int, dot I x y = I.length + 4*(z : Rat) := by
  obtain ⟨z,t⟩ := dot_parity h g
  rw [e,(prod_sign g).square] at t
  exact ⟨z,by grind⟩

theorem midpoint {I : List α} (d : I.Nodup) (b : I.length%2 = 0)
    {x y : α → Rat} (h : ∀ i ∈ I, Sign (x i)) (g : ∀ i ∈ I, Sign (y i))
    (e : prod I x = prod I y) :
    ∃ z : α → Rat, (∀ i ∈ I, Sign (z i)) ∧ dot I x z = 0 ∧ dot I z y = 0 := by
  let p := fun i => decide (x i = y i)
  let L := I.filter p
  let R := I.filter (fun i => !p i)
  have t : (L++R).Perm I := List.filter_append_perm p I
  have r : L.length%2 = 0 := by
    obtain ⟨w,z⟩ := congruent_products h g e
    rw [sign_count h g] at z
    have a : (L.length : Int) = (I.length : Int)+2*w := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast]
      change 2*(L.length : Rat)-I.length = _ at z
      simp only [Rat.intCast_ofNat]; grind
    omega
  have s : R.length%2 = 0 := by
    have := t.length_eq
    rw [List.length_append] at this; omega
  obtain ⟨a,ha,za⟩ := even_balanced (show L.Nodup from d.filter _) r
  obtain ⟨c,hc,zc⟩ := even_balanced (show R.Nodup from d.filter _) s
  let z := fun i => x i * (if p i then a i else c i)
  have u (i : α) (hi : i ∈ L) : x i*z i = a i ∧ z i*y i = a i := by
    obtain ⟨b,hb⟩ := List.mem_filter.mp hi
    have q : x i = y i := of_decide_eq_true hb
    have := (h i b).square; unfold z; rw [if_pos hb]; grind
  have v (i : α) (hi : i ∈ R) : x i*z i = c i ∧ z i*y i = -c i := by
    obtain ⟨b,hb⟩ := List.mem_filter.mp hi
    have q : ¬ p i := by simpa using hb
    have r : x i ≠ y i := by simpa [p] using q
    have hx := h i b
    have hy := g i b
    unfold z; rw [if_neg q]; unfold Sign at hx hy; grind
  refine ⟨z,?_,?_,?_⟩
  · intro i hi
    apply (h i hi).mul
    split
    · exact ha i (List.mem_filter.mpr ⟨hi,by assumption⟩)
    · exact hc i (List.mem_filter.mpr ⟨hi,by simp [*]⟩)
  · rw [dot,← total_perm t,total_append,total_congr (fun i hi => (u i hi).1),
      total_congr (fun i hi => (v i hi).1),za,zc,Rat.add_zero]
  · rw [dot,← total_perm t,total_append,total_congr (fun i hi => (u i hi).2),
      total_congr (l := R) (g := fun i => (-1)*c i) (fun i hi => by rw [(v i hi).2]; grind),
      mul_total,za,zc]; grind

theorem signs_mod_four {I : List α} {x y : α → Rat}
    (h : ∀ i ∈ I, Sign (x i)) (g : ∀ i ∈ I, Sign (y i)) :
    prod I x = prod I y ↔ ∃ z : Int, total I x - total I y = 4*(z : Rat) := by
  have r : ∀ _ ∈ I, Sign 1 := fun _ _ => .inl rfl
  obtain ⟨u,a⟩ := dot_parity h r
  obtain ⟨v,b⟩ := dot_parity g r
  have w : prod I (fun _ => 1) = 1 := by
    clear a b h g r
    induction I <;> simp only [prod_nil,prod_cons, *,Rat.one_mul]
  simp only [dot,w,Rat.mul_one] at a b
  constructor
  · intro e; exact ⟨u-v,by rw [Rat.intCast_sub]; grind⟩
  rintro ⟨z,t⟩
  have m : prod I x - prod I y = 4*((z-u+v : Int) : Rat) := by
    rw [Rat.intCast_add,Rat.intCast_sub]; grind
  have f := prod_sign h
  have l := prod_sign g
  have k : -4 < 4*((z-u+v : Int) : Rat) ∧ 4*((z-u+v : Int) : Rat) < 4 := by
    unfold Sign at f l; grind
  have a1 : (-1 : Int) < z-u+v := Rat.intCast_lt_intCast.mp (by simp; grind)
  have a2 : z-u+v < (1 : Int) := Rat.intCast_lt_intCast.mp (by simp; grind)
  rw [show z-u+v = 0 by omega] at m
  simp at m; grind

end FJ.MaxDet
