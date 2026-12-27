import FJ.Combinatorics.MaximalDeterminants.MatchSides

/-! The two eigenspaces of a matching give complementary weighing matrices. -/

namespace FJ.MaxDet

variable {α β : Type} {I R : List α} {J S : List β} {H U V P T : Matrix α β}
  {w n : Rat}

def halfSum (U V : Matrix α β) := fun i j => (U i j+V i j)/2
def halfDiff (U V : Matrix α β) := fun i j => (U i j-V i j)/2

def signedBlocks (P T : Matrix α β) :=
  join (addM P T) (subM P T) (subM P T) (addM P T)

structure Weighing [DecidableEq α] (R : List α) (S : List β) (P T : Matrix α β) (w : Rat) : Prop where
  plus : Signs (addM P T) R S
  minus : Signs (subM P T) R S
  first : Orthogonal R S P (w+1)
  second : Orthogonal R S T (w-1)

theorem half_add (U V : Matrix α β) : addM (halfSum U V) (halfDiff U V) = U := by
  funext i j; unfold halfSum halfDiff addM; grind

theorem half_sub (U V : Matrix α β) : subM (halfSum U V) (halfDiff U V) = V := by
  funext i j; unfold halfSum halfDiff subM; grind

theorem half_gram (S : List β) (U V : Matrix α β) (i k : α) :
    gram S (halfSum U V) i k =
      (gram S U i k + gram S V i k + (dot S (U i) (V k) + dot S (V i) (U k)))/4 ∧
    gram S (halfDiff U V) i k =
      (gram S U i k + gram S V i k - (dot S (U i) (V k) + dot S (V i) (U k)))/4 := by
  simp only [gram_at,dot,← total_add,← total_sub,Rat.div_def,← total_mul]
  constructor <;> apply total_congr <;> intro j _ <;> simp only [halfSum,halfDiff] <;> grind

variable [DecidableEq α]

theorem weighing_of_blocks (u : Signs U R S) (v : Signs V R S)
    (s : ∀ i ∈ R, ∀ k ∈ R, gram S U i k + gram S V i k = n*δ i k)
    (c : ∀ i ∈ R, ∀ k ∈ R, dot S (U i) (V k) + dot S (V i) (U k) = 4*δ i k) :
    Weighing R S (halfSum U V) (halfDiff U V) (n/4) := by
  refine ⟨by rwa [half_add],by rwa [half_sub],?_,?_⟩
  · intro i hi k hk
    rw [(half_gram S U V i k).1,s i hi k hk,c i hi k hk]; grind
  intro i hi k hk
  rw [(half_gram S U V i k).2,s i hi k hk,c i hi k hk]; grind

/-- The nonzero entry in each complementary pair is a sign. -/
theorem Weighing.support (g : Weighing R S P T w) {i : α} {j : β} (hi : i ∈ R) (hj : j ∈ S) :
    Sign (P i j) ∧ T i j = 0 ∨ P i j = 0 ∧ Sign (T i j) := by
  have x := g.plus i hi j hj
  have y := g.minus i hi j hj
  unfold addM at x; unfold subM at y
  rcases x with x|x <;> rcases y with y|y
  · left; exact ⟨.inl (by grind),by grind⟩
  · right; exact ⟨by grind,.inl (by grind)⟩
  · right; exact ⟨by grind,.inr (by grind)⟩
  left; exact ⟨.inr (by grind),by grind⟩

namespace Band

variable [DecidableEq β] {f : α → α} {h : β → β}

theorem Tight.weighing (g : Tight I J H n) (d : Side I R (quarter J H n) f)
    (b : Side J S (quarter I (transpose H) n) h) :
    let V := other (quarter J H n) f H
    Weighing R S (halfSum H V) (halfDiff H V) (n/4) :=
  weighing_of_blocks (fun _ hi _ hj => g.signs _ (d.sub hi) _ (b.sub hj))
    (fun i hi j hj => (d.sign i hi).mul (g.signs _ (d.mem hi) j (b.sub hj)))
    (fun _ hi _ hk => g.inner_same d b hi hk) (fun _ hi _ hk => g.inner_across d b hi hk)

/-- Both index lists split into equal halves. The equations specify all
    four blocks, including the row and column signs. -/
theorem Tight.normal_form (g : Tight I J H n) :
    ∃ (R : List α) (S : List β) (f : α → α) (h : β → β) (P T : Matrix α β),
      Side I R (quarter J H n) f ∧ Side J S (quarter I (transpose H) n) h ∧
      R.length = S.length ∧ Weighing R S P T (n/4) ∧
      ∀ i ∈ R, ∀ j ∈ S,
        H i j = P i j + T i j ∧
        quarter J H n i (f i)*H (f i) j = P i j - T i j ∧
        quarter I (transpose H) n j (h j)*H i (h j) = P i j - T i j ∧
        quarter I (transpose H) n j (h j)*(quarter J H n i (f i)*H (f i) (h j)) = P i j + T i j := by
  obtain ⟨R,f,d⟩ := g.matching.side g.rows
  obtain ⟨S,h,b⟩ := g.transposed.matching.side g.cols
  have t := d.size
  have u := b.size
  have v := g.equal
  refine ⟨R,S,f,h,_,_,d,b,by omega,g.weighing d b,?_⟩
  intro i hi j hj
  have e := g.opposite d b hi hj
  have y := g.diagonal_block d b hi hj
  unfold halfSum halfDiff
  unfold other at *
  grind

end Band
end FJ.MaxDet
