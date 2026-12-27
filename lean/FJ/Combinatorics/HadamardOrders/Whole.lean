import FJ.Combinatorics.HadamardOrders.Twin
import FJ.Combinatorics.HadamardOrders.Symmetric

/-! Assemble a partition with the two band labels. This argument
needs just the sites of each label, their edge masks, and a listing
of the labels containing each site. -/
namespace Skew.Band
open Index Poly Fitting Extension LocalFrames
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β κ σ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] [Index σ] [DecidableEq σ]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {n b k : Nat} {s : Int} {E : ∀ b, D b → D b → Prop}
  {f : ∀ b, Embedding (D b) σ} {M : ∀ b, Mat (D b × κ)}

theorem pin_pad (g : Embedding α σ) {V : Mat (α × κ)} {e : α → α → Prop}
    (h : Pinned V e s) (x y : σ × κ) :
    On (edge g e x.1 y.1) (pad (withMore g κ) V x y) := by
  by_cases a : In g x.1 ∧ In g y.1
  · obtain ⟨x,u⟩ := x
    obtain ⟨y,v⟩ := y
    change In g x ∧ In g y at a
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := a
    change On (edge g e (g.loc i) (g.loc j))
      (pad (withMore g κ) V ((withMore g κ).loc (i,u)) ((withMore g κ).loc (j,v)))
    rw [on_edge,pad_at]
    exact h.entry (i,u) (j,v)
  · constructor
    · rintro ⟨i,j,p,q,_⟩
      exact False.elim (a ⟨⟨i,p⟩,⟨j,q⟩⟩)
    · intro _
      apply Classical.byContradiction; intro ne
      obtain ⟨i,j⟩ := pad_active (withMore g κ) V x y ne
      exact a ⟨(in_more g x).mp i,(in_more g y).mp j⟩

theorem pad_symmetric (g : Embedding α σ) {V : Mat α} (e : Vᵀ = V) :
    (pad g V)ᵀ = pad g V := by
  ext i j
  have t (x y : α) : V y x = V x y := congrArg (fun M : Mat α => M x y) e
  by_cases a : In g i <;> by_cases b : In g j <;> simp [pad,a,b]
  exact t _ _

noncomputable def present (κ : Type) (f : ∀ b, Embedding (D b) σ)
    (x : σ × κ) (i : β) := decide (In (f i) x.1)

theorem whole_cover (d : partition (fun _ _ => True) f E)
    (a : ∀ i, Pinned (M i) (E i) s) :
    Cover (present κ f) (present κ f) (fun i => pad (withMore (f i) κ) (M i)) s := by
  constructor
  · intro i x y h
    obtain ⟨u,v⟩ := pad_active _ _ x y h
    simpa only [present,decide_eq_true_eq,in_more] using And.intro u v
  · intro x y
    obtain ⟨e,u⟩ := d x.1 y.1
    obtain ⟨i,p⟩ := e.mp trivial
    exact ⟨i,(pin_pad (f i) (a i) x y).1 p,fun j ne =>
      (pin_pad (f j) (a j) x y).2 (fun z => ne (u j i z p))⟩
  · intro i x y
    simpa only [present,decide_eq_true_eq,in_more] using
      pad_rows (withMore (f i) κ) (a i).gram.rows x y

theorem whole_hadamard (c : size σ = 2^k * n)
    (l : incidence k f) (d : partition (fun _ _ => True) f E)
    (a : ∀ i, Pinned (M i) (E i) ((size κ:Int)*n)) :
    SymmetricHadamard (size κ * (2^k * 2^k) * n) ∧
    Hadamard (size κ * (2^k * 2^k) * n) := by
  have e : Listing (Bits k) (present κ f) := by
    intro x
    obtain ⟨g,u⟩ := l x.1
    exact ⟨g,fun i => by simpa only [present,decide_eq_true_eq] using u i⟩
  obtain ⟨L,h⟩ := walsh_frames e
  let V i := pad (withMore (f i) κ) (M i)
  have w : size (σ × κ) = 2^k * n * size κ := by rw [size_prod,c]
  have z : size ((σ × κ) × Bits k) = size κ * (2^k * 2^k) * n := by
    rw [size_prod,w,bit_count]; ac_rfl
  have v := whole_cover d a
  have t : (glue L L V)ᵀ = glue L L V :=
    symmetric L (fun i => pad_symmetric _ (a i).symm)
  have g : glue L L V * (glue L L V)ᵀ = (size ((σ × κ) × Bits k):Int) •ₘ 1 := by
    rw [gram h h v,z,bit_count]
    simp only [Int.natCast_mul]
    congr 1; ac_rfl
  rw [← z]
  exact ⟨symmetric_extract _ t (by unfold Square; rwa [t] at g) (LocalFrames.signs h h v),
    ordinary_of_rows _ (LocalFrames.signs h h v) g⟩

end Skew.Band
