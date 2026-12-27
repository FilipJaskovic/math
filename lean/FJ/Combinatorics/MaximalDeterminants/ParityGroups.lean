import FJ.Combinatorics.MaximalDeterminants.BottomProducts

/-! Projection to the groups of odd multiplicity. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)}

def gate (B : Matrix α α) (b x : Option α) := δ b x + complete B b x

theorem gate_finite (h : SkewCore I B) {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    gate B (some i) (some j) = -signCore B j i := by
  have := h.skew i hi j hj
  simp only [gate,complete,signCore,δ,Option.some.injEq]
  grind

theorem gate_inf (B : Matrix α α) (i : Option α) : gate B i none = 1 := by
  cases i <;> simp [gate,complete,δ] <;> grind

theorem gate_sign (h : SkewCore I B) {b x : Option α} (hb : b ∈ extend I) (hx : x ∈ extend I) :
    Sign (gate B b x) := by
  unfold gate
  by_cases e : b = x
  · subst x; rw [(core_skew h).self hb,δ_self,Rat.add_zero]; exact .inl rfl
  rw [δ_zero e,Rat.zero_add]; exact (core_skew h).off _ hb _ hx e

theorem gate_prod (h : SkewCore I B) (d : I.Nodup) (o : I.length%4 = 3)
    {x : Option α} (hx : x ∈ extend I) : prod (extend I) (fun b => gate B b x) = 1 := by
  cases x with
  | none => simp only [gate_inf,prod_one]
  | some i =>
    have u := vertex_mem.mp hx
    have e : prod I (fun j => gate B (some j) (some i)) = -1 := by
      refine odd_negatives (t := (I.length/4 : Nat))
        (fun _ hj => gate_sign h (vertex_mem.mpr hj) hx) ?_
      rw [total_congr (fun _ hj => gate_finite h hj u),total_minus,core_rows h d u,
        Rat.intCast_natCast]
      have eq := congrArg (fun n : Nat => (n : Rat))
        (show I.length = 4*(I.length/4)+3 by omega)
      simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at eq
      grind
    rw [extend,prod_cons,prod_map,e]
    change gate B none (some i)*(-1) = 1
    rw [gate,δ_zero (by simp),complete]; grind

omit [DecidableEq α] in
theorem direction_sign (v : Item α) : Sign (direction v) := by
  unfold direction pm Sign; split <;> simp

theorem factor_pm (h : SkewCore I B) {v : Item α} (hv : block v ∈ extend I)
    {b : Option α} (hb : b ∈ extend I) :
    bottomValue B b none v * (if block v = b then direction v else 1) =
      direction v * gate B b (block v) := by
  rcases v with ⟨t,x,i⟩
  by_cases q : x = b
  · subst x
    simp only [bottomValue,matrix,half,axis,lower,tensor,block,direction,rect,gate,(core_skew h).self hb]
    grind
  simp only [bottomValue,matrix,half,axis,lower,tensor,block,direction,rect,gate,δ_zero (Ne.symm q)]
  grind

theorem Selection.balance (a : Selection I B T s) (h : SkewCore I B)
    {b : Option α} (hb : b ∈ extend I) :
    s * prod (slice T block b) direction =
    prod T direction * prod T (fun v => gate B b (block v)) := by
  rw [← a.bottom b hb none (star_mem _),slice,prod_filter,← prod_times,← prod_times]
  simp only [decide_eq_true_eq]
  exact prod_congr fun v hv => factor_pm h (a.inside _ hv).1 hb

theorem Selection.orientation (a : Selection I B T s) (h : SkewCore I B)
    (d : I.Nodup) (o : I.length%4 = 3) : prod T direction = 1 := by
  have g : prod (extend I) (fun b => s * prod (slice T block b) direction) =
      prod (extend I) (fun b => prod T direction * prod T (fun v => gate B b (block v))) :=
    prod_congr fun _ hb => a.balance h hb
  have e : (extend I).length%2 = 0 := by rw [length_extend]; omega
  have t := prod_sign (l := T) (fun v _ => direction_sign v)
  rw [prod_times (extend I) (fun _ => s) (fun b => prod (slice T block b) direction),
    prod_const,a.sign.even_pow e,Rat.one_mul,
    ← parts_prod (extend_unique d) a.uniq (fun v hv => (a.inside v hv).1) direction,
    prod_times (extend I) (fun _ => prod T direction) (fun b => prod T (fun v => gate B b (block v))),
    prod_const,t.even_pow e,Rat.one_mul,
    prod_comm (extend I) T (fun b v => gate B b (block v)),
    prod_congr (g := fun _ => 1) (fun v hv => gate_prod h d o (a.inside v hv).1),prod_one] at g
  exact g

def oddFinite (I : List α) (T : List (Item α)) :=
  I.filter (fun i => decide ((slice T block (some i)).length%2 = 1))

theorem Selection.reduce (a : Selection I B T s) (h : SkewCore I B)
    (d : I.Nodup) (o : I.length%4 = 3) {b : Option α} (hb : b ∈ extend I) :
    s * prod (slice T block b) direction = prod (oddFinite I T) (fun i => gate B b (some i)) := by
  rw [a.balance h hb,a.orientation h d o,Rat.one_mul,
    parts_prod (extend_unique d) a.uniq (fun v hv => (a.inside v hv).1),
    extend,prod_cons,prod_map,oddFinite,prod_filter]
  have z : prod (slice T block none) (fun v => gate B b (block v)) = 1 := by
    rw [prod_congr (g := fun _ => 1) (fun v hv => by rw [(mem_slice.mp hv).2,gate_inf]),prod_one]
  rw [z,Rat.one_mul]
  apply prod_congr
  intro i hi
  rw [prod_congr (g := fun _ => gate B b (some i)) (fun v hv => by rw [(mem_slice.mp hv).2]),
    prod_const]; simp only [decide_eq_true_eq]
  have e := gate_sign h hb (vertex_mem.mpr hi)
  split
  · exact e.odd_pow (by assumption)
  · exact e.even_pow (by omega)

end FJ.MaxDet.Design
