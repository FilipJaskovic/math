import FJ.Combinatorics.MaximalDeterminants.DesignMargins

/-! Skew doubling, both before and after normalization at infinity. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α}

def bits := [false,true]

def walsh (a b : Bool) : Rat := if a && b then -1 else 1

def turn (a b : Bool) : Rat := if a = b then 0 else pm a

def larger (B : Matrix α α) (x y : α × Bool) :=
  B x.1 y.1 * walsh x.2 y.2 + δ x.1 y.1 * turn x.2 y.2

def squareStep (B : Matrix α α) (a : Rat) (u v : Matrix Bool Bool) (x y : α × Bool) :=
  B x.1 y.1 * u x.2 y.2 + a * δ x.1 y.1 * v x.2 y.2

theorem step_gram (d : I.Nodup) {x y : α × Bool}
    (hx : x.1 ∈ I) (hy : y.1 ∈ I) (a : Rat) (u v : Matrix Bool Bool)
    (skew : B x.1 y.1 = -B y.1 x.1)
    (comm : mm bits u (transpose v) x.2 y.2 = mm bits v (transpose u) x.2 y.2) :
    gram (pairs I bits) (squareStep B a u v) x y =
      gram I B x.1 y.1 * gram bits u x.2 y.2 + a*a*δ x.1 y.1 * gram bits v x.2 y.2 := by
  have t (k : α) : total bits (fun b =>
      squareStep B a u v x (k,b)*squareStep B a u v y (k,b)) =
      (B x.1 k*B y.1 k)*gram bits u x.2 y.2 +
      (δ y.1 k*B x.1 k)*(a*mm bits u (transpose v) x.2 y.2) +
      (δ x.1 k*B y.1 k)*(a*mm bits v (transpose u) x.2 y.2) +
      (δ x.1 k*δ y.1 k)*(a*a*gram bits v x.2 y.2) := by
    simp only [gram,mm,transpose,← mul_total,← total_add]
    apply total_congr
    intro b _
    simp only [squareStep]; grind
  unfold gram mm transpose
  rw [total_pairs,total_congr (fun k _ => t k)]
  simp only [total_add,total_mul]
  rw [total_δ d hy (B x.1),total_δ d hx (B y.1),total_δ d hx (δ y.1),δ_symm y.1 x.1,comm]
  unfold gram mm transpose; grind

theorem skew_double (h : Skew I B) (d : I.Nodup) : Skew (pairs I bits) (larger B) := by
  have t : ∀ a b, walsh a b = walsh b a := by decide +kernel
  have z : ∀ a b, turn a b = -turn b a := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    unfold larger
    rw [t x.2 y.2,z x.2 y.2,h.skew _ (mem_pairs.mp hx).1 _ (mem_pairs.mp hy).1,δ_symm x.1 y.1]
    grind
  · intro x hx y hy n
    by_cases q : x.1 = y.1
    · have a : x.2 ≠ y.2 := fun e => n (Prod.ext q e)
      rw [larger,← q,h.self (mem_pairs.mp hx).1,δ_self,Rat.zero_mul,Rat.zero_add,Rat.one_mul,
        turn,if_neg a]; unfold pm Sign; split <;> simp
    rw [larger,δ_zero q,Rat.zero_mul,Rat.add_zero]
    exact (h.off _ (mem_pairs.mp hx).1 _ (mem_pairs.mp hy).1 q).mul
      (by unfold walsh Sign; split <;> simp)
  intro x hx y hy
  have r := (mem_pairs.mp hx).1
  have s := (mem_pairs.mp hy).1
  have eq : larger B = squareStep B 1 walsh turn := by
    funext a b; simp [larger,squareStep,Rat.one_mul]
  have w : ∀ i j, gram bits walsh i j = 2*δ i j := by decide +kernel
  have g : ∀ i j, gram bits turn i j = δ i j := by decide +kernel
  have c : ∀ i j, mm bits walsh (transpose turn) i j =
      mm bits turn (transpose walsh) i j := by decide +kernel
  rw [eq,step_gram d r s 1 walsh turn (h.skew _ r _ s) (c _ _),h.gramEq _ r _ s,
    w,g,δ_pair,length_pairs,Rat.natCast_mul,show (bits.length : Rat) = 2 by decide]
  grind

/-- After normalization the last finite point has a single label. -/
def doubled (I : List α) := extend (pairs I bits)

def signedTwo (a b : Bool) : Rat := if a || b then -1 else 1

def doubleCore (B : Matrix α α) : Matrix (Option (α × Bool)) (Option (α × Bool))
  | none, none => 0
  | none, some j => -pm j.2
  | some i, none => pm i.2
  | some i, some j => squareStep B (-1) signedTwo turn i j

def identify : Option (Option (α × Bool)) → Option α × Bool
  | none => (none,true)
  | some none => (none,false)
  | some (some (i,t)) => (some i,t)

def normalizeSign : Option (Option (α × Bool)) → Rat
  | some (some (_,t)) => pm t
  | _ => 1

theorem normalized_double (B : Matrix α α) (i j : Option (Option (α × Bool))) :
    complete (doubleCore B) i j =
      normalizeSign i * larger (complete B) (identify i) (identify j) * normalizeSign j := by
  rcases i with _|(_|⟨a,_|_⟩) <;> rcases j with _|(_|⟨b,_|_⟩) <;>
    simp [complete,doubleCore,normalizeSign,larger,identify,squareStep,walsh,signedTwo,turn,pm,δ] <;> grind

end FJ.MaxDet.Design
