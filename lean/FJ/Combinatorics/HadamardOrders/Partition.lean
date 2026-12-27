import FJ.Combinatorics.HadamardOrders.Placements

/-! Final reduction to the edge partition with dyadic incidence.
The piece types may have different numbers of sites. -/
namespace Skew.Fitting
open Quartic Extension Band Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {β σ : Type} [Index β] [DecidableEq β] [Index σ] [DecidableEq σ]
  {D : β → Type} [∀ b, Index (D b)] [∀ b, DecidableEq (D b)]
  {n : Nat} {s : Int} {E : ∀ b, D b → D b → Prop}
  {f : ∀ b, Embedding (D b) σ} {M N : ∀ b, Mat (Place (D b) n)}

noncomputable def active (f : ∀ b, Embedding (D b) σ) (i : Place σ n) (b : β) :=
  decide (In (f b) i.1.1)

theorem fill_weighted (f : ∀ b, Embedding (D b) σ) (g : ∀ b, Norm (M b) s) :
    Weighted (active f) (fun b => fill (f b) (M b)) s := by
  constructor
  · intro b i j ne
    obtain ⟨u,v⟩ := pad_active (expandMap (f b) n) (M b) i j ne
    simp only [active,decide_eq_true_eq]
    exact ⟨(within _ _ _).mp u,(within _ _ _).mp v⟩
  · intro b i j
    simpa only [active,decide_eq_true_eq,within,fill] using
      pad_rows (expandMap (f b) n) (g b).rows i j

/-- At each site its incident placements are indexed bijectively
by words of length k. -/
def incidence (k : Nat) (f : ∀ b, Embedding (D b) σ) :=
  ∀ x : σ, ∃ l : Embedding (Bits k) β, ∀ b, In (f b) x ↔ In l b

/-- The placed graphs give a disjoint union with edge set G. -/
def partition (G : σ → σ → Prop) (f : ∀ b, Embedding (D b) σ)
    (E : ∀ b, D b → D b → Prop) :=
  ∀ x y, (G x y ↔ ∃ b, edge (f b) (E b) x y) ∧
    ∀ b c, edge (f b) (E b) x y → edge (f c) (E c) x y → b = c

theorem fill_board {G : σ → σ → Prop} (d : partition G f E) (b₀ : β)
    (g : ∀ b, Tile (E b) (M b) (N b) s) :
    Board (active f) (fun b => fill (f b) (M b)) (fun b => fill (f b) (N b)) s G := by
  refine ⟨fill_weighted f (fun b => (g b).left),fill_weighted f (fun b => (g b).right),?_⟩
  intro x y
  obtain ⟨a,u⟩ := d x.1 y.1
  have pick : ∃ b, (G x.1 y.1 ↔ edge (f b) (E b) x.1 y.1) ∧
      ∀ c, c ≠ b → ¬edge (f c) (E c) x.1 y.1 := by
    by_cases h : G x.1 y.1
    · obtain ⟨b,e⟩ := a.mp h
      exact ⟨b,iff_of_true h e,fun c ne k => ne (u c b k e)⟩
    · have off (b : β) : ¬edge (f b) (E b) x.1 y.1 := fun t => h (a.mpr ⟨b,t⟩)
      exact ⟨b₀,iff_of_false h (off b₀),fun c _ => off c⟩
  obtain ⟨b,v,z⟩ := pick
  have h (c : β) (ne : c ≠ b) := all_zero (fill_pair (f c) (g c) x y) (z c ne)
  refine ⟨b,?_,fun c ne i j => (h c ne i j).1,fun c ne i j => (h c ne i j).2.2.1,
      fun c ne i j => (h c ne i j).2.1,fun c ne i j => (h c ne i j).2.2.2⟩
  rw [v]
  exact fill_pair (f b) (g b) x y

theorem from_partition {v k h n : Nat} {f : ∀ b, Embedding (D b) (Site (Bits k) v)}
    (e : v = 2*h+1) (l : incidence k f) (d : partition unequal f E)
    (tiles : ∀ b, ∃ M N : Mat (Place (D b) n), Tile (E b) M N (32*((v:Int)-1))) :
    Amicable (16*(2^(10*(k+3))*2^(4*(n+1)+1))*v) := by
  let M := fun b => Classical.choose (tiles b)
  let N := fun b => Classical.choose (Classical.choose_spec (tiles b))
  have g (b : β) : Tile (E b) (M b) (N b) (32*((v:Int)-1)) :=
    Classical.choose_spec (Classical.choose_spec (tiles b))
  have q : Listing (Bits k) (active (n:=n) f) := by
    intro i
    obtain ⟨z,u⟩ := l i.1.1
    exact ⟨z,fun b => by simpa only [active,decide_eq_true_eq] using u b⟩
  obtain ⟨L,c⟩ := walsh_frames q
  obtain ⟨z,_⟩ := l (emptyWord k,⟨0,by omega⟩)
  exact assembled e (bit_count k) c (fill_board d (z.loc (emptyWord k)) g)

end Skew.Fitting
