import FJ.Combinatorics.HadamardOrders.Border

/-! Signed permutation blocks and conjugation on the pair bit. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α]

/-- Index order is colour, pair bit, pair label. -/
abbrev Coord (α : Type) := Bool × Bool × α
abbrev Coeff (α : Type) := Mat (Coord α)

/-- For each source pair and target colour there is a target pair.
On that pair the support is a permutation of the two bits. -/
def Matching (M : Coeff α) : Prop :=
  ∀ c d x, ∃ (y : α) (a : Bool), ∀ p q z,
    On (q = (p ^^ a) ∧ z = y) (M (c,p,x) (d,q,z))

/-- The noncentral coefficients reach the same pair for either colour. -/
def Panel (M : Coeff α) : Prop :=
  ∀ x, ∃ (y : α) (a : Bool), ∀ c d p q z,
    On (q = (p ^^ a) ∧ z = y) (M (c,p,x) (d,q,z))

/-- The colour signs are common to both entries of a nonzero pair block. -/
def Pattern (M : Coeff α) : Prop :=
  ∀ x, ∃ (y : α) (a : Bool) (s : Bool → Int) (e : Bool → Bool → Int),
    (∀ p, Sign (s p)) ∧ (∀ c d, Sign (e c d)) ∧ ∀ c d p q z,
    M (c,p,x) (d,q,z) = if q = (p ^^ a) ∧ z = y then e c d * s p else 0

theorem sign_mul {a b : Int} (x : Sign a) (y : Sign b) : Sign (a*b) := by
  rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> decide

theorem layer_pattern (M : Coeff α) (m : Matching M) (u v : Bool) :
    Pattern (layer u v M) := by
  intro x
  obtain ⟨y,a,h⟩ := m u v x
  refine ⟨y,a,fun p => M (u,p,x) (v,p ^^ a,y),fun c d => w c u * w d v,?_,?_,?_⟩
  · intro p; exact (h p _ _).1 ⟨rfl,rfl⟩
  · intro c d; exact sign_mul (w_sign c u) (w_sign d v)
  · intro c d p q z
    rw [layer_at]
    split
    · next e => rw [e.1,e.2]; grind
    · next e => simp [(h p q z).2 e]

theorem layer_pattern_tr (M : Coeff α) (m : Matching Mᵀ) (u v : Bool) :
    Pattern (layer u v M)ᵀ := by
  have e : (layer u v M)ᵀ = layer v u Mᵀ := by
    simp only [layer,tr_mul,tr_tr,assoc]
  rw [e]; exact layer_pattern _ m _ _

theorem Pattern.panel {M : Coeff α} (P : Pattern M) : Panel M := by
  intro x
  obtain ⟨y,a,s,e,hs,he,h⟩ := P x
  refine ⟨y,a,fun c d p q z => ?_⟩
  rw [h]
  exact ⟨fun t => by rw [if_pos t]; exact sign_mul (he c d) (hs p),
    fun t => if_neg t⟩

def had : Mat Bool := ⟨w⟩

def flipBit : Coeff α := (1 : Mat Bool) ⊗ (had ⊗ (1 : Mat α))

theorem flip_tr : (flipBit (α:=α))ᵀ = flipBit := by
  have t : hadᵀ = had := by apply Mat.ext; decide +kernel
  simp [flipBit,t]

theorem flip_sq : flipBit (α:=α) * flipBit = 2 •ₘ 1 := by
  have g : had * had = 2 •ₘ 1 := by apply Mat.ext; decide +kernel
  rw [flipBit,tensor_mul,tensor_mul,g,one_mul,one_mul]
  rw [← tensor_one (α:=Bool) (β:=Bool × α),← tensor_one (α:=Bool) (β:=α)]
  ext; simp only [tensor_at,scale_at];grind

theorem flip_entry (c d p q : Bool) (x y : α) :
    flipBit (c,p,x) (d,q,y) = if c = d ∧ x = y then w p q else 0 := by
  simp only [flipBit,tensor_at,one_at,had]
  split <;> split <;> split <;> grind

theorem flip_left (M : Coeff α) (c p : Bool) (x : α) (j : Coord α) :
    (flipBit (α:=α) * M) (c,p,x) j =
      M (c,false,x) j + w p true * M (c,true,x) j := by
  rw [mul_at]
  change sum (pairs [false,true] (pairs [false,true] elems))
    (fun t : Coord α => flipBit (c,p,x) t * M t j) = _
  rw [sum_pairs,sum_single [false,true] (by decide) c (by cases c <;> decide)]
  · rw [sum_pairs,sum_cons,sum_cons]
    have h (q : Bool) :
        sum elems (fun y => flipBit (c,p,x) (c,q,y) * M (c,q,y) j) =
        w p q * M (c,q,x) j := by
      rw [sum_single elems nodup x (mem x)]
      · simp [flip_entry]
      · intro t ne; simp [flip_entry,Ne.symm ne]
    rw [h,h];simp [sum,w]
  · intro d ne
    rw [sum_pairs]
    apply sum_vanish; intro q
    apply sum_vanish; intro t
    simp [flip_entry,Ne.symm ne]

theorem flip_right (M : Coeff α) (d q : Bool) (y : α) (i : Coord α) :
    (M * flipBit (α:=α)) i (d,q,y) =
      M i (d,false,y) + w q true * M i (d,true,y) := by
  change (M * flipBit (α:=α))ᵀ (d,q,y) i = _
  rw [tr_mul,flip_tr,flip_left];rfl

def twisted (M : Coeff α) : Coeff α :=
  ⟨fun i j => -(flipBit (α:=α) * M * flipBit (α:=α)) i j / 2⟩

theorem twist_tr (M : Coeff α) : (twisted M)ᵀ = twisted Mᵀ := by
  have t : (flipBit (α:=α) * M * flipBit (α:=α))ᵀ =
      flipBit (α:=α) * Mᵀ * flipBit (α:=α) := by
    rw [tr_mul,tr_mul,flip_tr,assoc]
  ext i j
  change -(flipBit (α:=α) * M * flipBit (α:=α))ᵀ i j / 2 = _
  rw [t]; rfl

theorem twisted_zero : twisted (0 : Coeff α) = 0 := by
  ext i j; simp [twisted]

private def entry (a p q : Bool) (f g e : Int) : Int :=
  if q = (p ^^ a) then e * (if p then g else f) else 0

private def small (a p q : Bool) (f g e : Int) : Int :=
  -((entry a false false f g e + w p true * entry a true false f g e) +
    w q true * (entry a false true f g e + w p true * entry a true true f g e))

private theorem small_check {f g e : Int} (hf : Sign f) (hg : Sign g) (he : Sign e)
    (a p q : Bool) :
    let t := small a p q f g e
    2 * (t/2) = t ∧ On (q = (p ^^ decide (f ≠ g))) (t/2) := by
  unfold On
  rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> rcases he with rfl|rfl <;>
    revert a p q <;> decide +kernel

theorem Pattern.twist {M : Coeff α} (P : Pattern M) :
    2 •ₘ twisted M = -(flipBit (α:=α) * M * flipBit (α:=α)) ∧ Panel (twisted M) := by
  suffices h : ∀ x, ∃ (y : α) (b : Bool), ∀ c d p q z,
      2 * twisted M (c,p,x) (d,q,z) =
        -(flipBit (α:=α) * M * flipBit (α:=α)) (c,p,x) (d,q,z) ∧
      On (q = (p ^^ b) ∧ z = y) (twisted M (c,p,x) (d,q,z)) by
    constructor
    · ext ⟨c,p,x⟩ ⟨d,q,z⟩
      obtain ⟨_,_,a⟩ := h x
      exact (a c d p q z).1
    · intro x
      obtain ⟨y,b,a⟩ := h x
      exact ⟨y,b,fun c d p q z => (a c d p q z).2⟩
  intro x
  obtain ⟨y,a,s,e,hs,he,h⟩ := P x
  refine ⟨y,decide (s false ≠ s true),fun c d p q z => ?_⟩
  simp only [twisted,flip_right,flip_left,h]
  by_cases eq : z = y
  · subst z
    simpa only [small,entry,and_true,if_true,Bool.false_eq_true,if_false] using
      small_check (hs false) (hs true) (he c d) a p q
  · simp [eq,On]

end Skew.Poly
