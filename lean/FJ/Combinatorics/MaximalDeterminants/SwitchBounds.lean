import FJ.Combinatorics.MaximalDeterminants.SwitchEnergy

/-! Counting positive interactions gives sharp bounds in terms of Hamming distance. -/

namespace FJ.MaxDet

variable {α β : Type} {I : List α} {J : List β} {H R : Matrix α β}
  {p q : α × β}

def positivePairs (I : List α) (J : List β) (H R : Matrix α β) :=
  let K := switches I J H R
  (pairs K K).filter (fun x => decide (interaction (switchPart H R) R x.1 x.2 = 1))

theorem mem_positivePairs : (p,q) ∈ positivePairs I J H R ↔
    p ∈ switches I J H R ∧ q ∈ switches I J H R ∧ interaction (switchPart H R) R p q = 1 := by
  simp [positivePairs,and_assoc]

theorem positive_disjoint (h : Signs H I J) (r : Signs R I J)
    (u : (p,q) ∈ positivePairs I J H R) : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  obtain ⟨a,b,c⟩ := mem_positivePairs.mp u
  have t := interaction_line h r a b
  grind

theorem sign_total {T : List α} {f : α → Rat} (h : ∀ i ∈ T, Sign (f i)) :
    total T f = 2*((T.filter (fun i => decide (f i = 1))).length : Rat)-T.length := by
  induction T with
  | nil => simp; grind
  | cons i T ih =>
    have u := ih (fun j hj => h j (by simp [hj]))
    rcases h i (by simp) with e|e <;> simp [e,u,Rat.natCast_add] <;> grind

theorem interaction_count (h : Signs H I J) (r : Signs R I J) :
    let K := switches I J H R
    total K (fun p => total K (interaction (switchPart H R) R p)) =
      2*((positivePairs I J H R).length : Rat)-K.length*K.length := by
  let K := switches I J H R
  let f (z : (α × β) × (α × β)) := interaction (switchPart H R) R z.1 z.2
  have g : ∀ z ∈ pairs K K, Sign (f z) := fun z hz =>
    interaction_sign h r (mem_pairs.mp hz).1 (mem_pairs.mp hz).2
  have t := sign_total g
  rw [total_pairs,length_pairs,Rat.natCast_mul] at t
  exact t

variable [DecidableEq α] [DecidableEq β]

theorem positive_count (d : I.Nodup) (e : J.Nodup) (h : Signs H I J) (r : Signs R I J) :
    let k : Rat := (switches I J H R).length
    ((positivePairs I J H R).length : Rat) ≤ k*(k-1) := by
  let K := switches I J H R
  have nd : K.Nodup := (pairs_nodup d e).filter _
  have t (p : α × β) (u : p ∈ K) : total K (interaction (switchPart H R) R p) ≤ K.length-2 := by
    have a (q : α × β) (v : q ∈ K) : interaction (switchPart H R) R p q ≤ 1-δ p q*2 := by
      by_cases w : p = q
      · subst q; rw [δ_self,interaction_line h r u u (.inl rfl)]; grind
      rw [δ_zero w]; have := (interaction_sign h r u v).absLe.2; grind
    have z := total_mono a
    rw [total_sub,total_const,total_δ nd u (fun _ => 2),Rat.mul_one] at z
    exact z
  have z := total_mono t
  rw [total_const] at z
  have f := interaction_count h r
  change total K (fun p => total K (interaction (switchPart H R) R p)) =
    2*((positivePairs I J H R).length : Rat)-K.length*K.length at f
  change _ ≤ (K.length : Rat)*(K.length-1)
  grind

namespace Band

theorem hadamard_switches (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    (p : 0 < J.length) (h : Hadamard I J H) (r : Signs R I J) :
    let k : Rat := (switches I J H R).length
    Q I J R J.length = 8*k*(J.length-k) + 16*(positivePairs I J H R).length := by
  have g : Q I J R J.length = energy I I (subM (gram J R) (gram J H)) := by
    unfold Q
    rw [energy_sum,energy_sum]
    apply total_congr
    intro i hi
    apply total_congr
    intro j hj
    unfold dev subM diag
    rw [h.2 i hi j hj]
  dsimp only
  rw [g,switch_formula,cross_energy e (h.transposed d e len p).2,
    switch_energy h.1 r,interaction_count h.1 r,len]
  grind

theorem switch_bounds (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    (p : 0 < J.length) (h : Hadamard I J H) (r : Signs R I J) :
    let k : Rat := (switches I J H R).length
    8*k*(J.length-k) ≤ Q I J R J.length ∧ Q I J R J.length ≤ 8*k*(J.length+k-2) := by
  have v := positive_count d e h.1 r
  have z : 0 ≤ ((positivePairs I J H R).length : Rat) := Rat.natCast_nonneg
  dsimp only at v ⊢
  rw [hadamard_switches d e len p h r]
  grind

end Band
end FJ.MaxDet
