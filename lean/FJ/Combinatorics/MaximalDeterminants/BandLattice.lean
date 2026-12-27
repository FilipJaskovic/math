import FJ.Combinatorics.MaximalDeterminants.ParityEnergy

/-! For constant row and column products the squared error is a multiple of 64.
One can use the column sums directly, without any signing. -/

namespace FJ.MaxDet.Band

variable {α β : Type} {I : List α} {J : List β} {H : Matrix α β} {n : Rat}

theorem gram_total (I : List α) (J : List β) (H : Matrix α β) :
    total I (fun i => total I (gram J H i)) =
      total J (fun j => colSum I H j*colSum I H j) := by
  have t : total I (fun i => total I (gram J H i)) =
      form I (gram J H) (fun _ => 1) := by
    simp only [form,mv,dot,Rat.mul_one]
  rw [t,form_gram]
  simp only [gain,mv,dot,Rat.mul_one,colSum,rowSum]

theorem Shape.mult_four (g : Shape I J H n) : ModFour n 0 := by
  have q := g.four
  refine ⟨(J.length/4 : Nat),?_⟩
  rw [Rat.intCast_natCast,← g.size]
  have z := size_cast (n := J.length/4) (j := 0)
    (show J.length = 4*(J.length/4)+0 by omega)
  simpa [base,Rat.add_zero,Rat.zero_add] using z

theorem Shape.sum_squares (g : Shape I J H n) (v : Uniform J I (transpose H)) :
    ModFour (total J (fun j => colSum I H j*colSum I H j/4)) 0 := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil J (by
    have := g.width
    intro e; rw [e,List.length_nil] at this; omega)
  have f : Integral (colSum I H k/2) := sign_half_integral (g.signs.transposed k hk)
    (by rw [g.equal]; have := g.four; omega)
  have t (j : β) (hj : j ∈ J) :
      ModFour (colSum I H j*colSum I H j/4) (colSum I H k*colSum I H k/4) :=
    half_square_congr (g.signs.transposed.uniform_iff.mp v _ hj _ hk) f
  apply (ModFour.total_congr t).trans
  obtain ⟨z,e⟩ := f
  obtain ⟨w,r⟩ := g.mult_four
  refine ⟨w*(z*z),?_⟩
  rw [total_const,g.size,r,Rat.intCast_mul,Rat.intCast_mul,
    show colSum I H k = 2*(z : Rat) by grind]
  grind

variable [DecidableEq α]

def quarter (J : List β) (H : Matrix α β) (n : Rat) := fun i j => dev J H n i j/4

theorem quarter_symm (J : List β) (H : Matrix α β) (n : Rat) :
    Symmetric (quarter J H n) := by
  intro i j
  rw [quarter,quarter,dev_symm J H n i j]

theorem Shape.quarter_zero (g : Shape I J H n) {i : α} (hi : i ∈ I) :
    quarter J H n i i = 0 := by rw [quarter,g.diag_zero hi]; grind

theorem Shape.quarter_integral (g : Shape I J H n) (u : Uniform I J H) :
    ∀ i ∈ I, ∀ k ∈ I, Integral (quarter J H n i k) :=
  fun i hi k hk => g.aligned hi hk (u i hi k hk)

theorem quarter_energy (I : List α) (J : List β) (H : Matrix α β) (n : Rat) :
    Q I J H n = 16*energy I I (quarter J H n) := by
  have g : dev J H n = fun i j => 4*quarter J H n i j := by
    funext i j; unfold quarter; grind
  rw [Q,g,energy_scaled]; grind

theorem Shape.lattice (g : Shape I J H n) (u : Uniform I J H) (v : Uniform J I (transpose H)) :
    ModFour (energy I I (quarter J H n)) 0 := by
  have s := g.sum_squares v
  have z := Integral.sum_square (g.quarter_integral u) (quarter_symm J H n)
    (fun _ hi => g.quarter_zero hi)
  have q : total I (fun i => total I (quarter J H n i)) =
      total J (fun j => colSum I H j*colSum I H j/4) - n*n/4 := by
    have a (i : α) (hi : i ∈ I) : total I (quarter J H n i) =
        (total I (gram J H i)-n)/4 := by
      unfold quarter dev subM diag
      simp only [Rat.div_def,total_mul,total_sub,mul_total,
        Design.delta_total g.rows hi,Rat.mul_one]
    rw [total_congr a]
    simp only [Rat.div_def,total_mul,total_sub,total_const,g.rowSize,gram_total]
    grind
  rw [q] at z
  have r : ModFour (n*n/4) 0 := by
    obtain ⟨a,e⟩ := g.mult_four
    exact ⟨a*a,by rw [e,Rat.intCast_mul]; grind⟩
  have b := z.trans (s.sub r)
  rwa [show (0 : Rat)-0 = 0 by grind] at b

end FJ.MaxDet.Band
