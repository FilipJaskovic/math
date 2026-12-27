import FJ.Combinatorics.HadamardOrders.ClockPowers
import FJ.Combinatorics.HadamardOrders.TriProduct

/-! Read the crossed band after colouring by the xor of the extra
Walsh bit and the packet colour. -/
namespace Skew.Quartic
open Band Poly Block Evaluation Index Tree
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] {r n : Nat} {s : Bool} {f : α → α} {w : α → Bool}

def mark {κ : Type} (z : β × α) (x : Colour) (i : Bool) (a : κ) :=
  ((cell z x,i),a)

theorem read_band (s : Bool) (w : α → Bool) (V : Fin r → Mat κ)
    (q : singleTime r f) (z z' : β × α) (x y : Colour)
    (h : z.1 = z'.1) (k : Fin r) (hk : walk f k.val z.2 = z'.2) :
    ∃ d : Int, Sign d ∧ ∀ (i j : Bool) (a b : κ),
      crossBand β s f w V (mark z x i a) (mark z' y j b) =
        d * (1 : Mat Bool) i j * V k a b := by
  refine ⟨_,(path_on s f w k.val z.2 z'.2 x y).1 hk,?_⟩
  intro i j a b
  rw [band_expand]
  let M := fun l => crossing β s f w V l (mark z x i a) (mark z' y j b)
  change sum elems M = _
  rw [sum_single elems nodup k (mem k)]
  · simp [M,crossing,mark,cell,h]
  · intro l ne
    have d := (path_on s f w l.val z.2 z'.2 x y).2
      (fun e => ne (q z.2 l k (e.trans hk.symm)))
    simp [M,crossing,mark,cell,d]

theorem miss_band (s : Bool) (w : α → Bool) (V : Fin r → Mat κ)
    {z z' : β × α} (e : ¬hits r f z z') (x y : Colour) (i j : Bool) (a b : κ) :
    crossBand β s f w V (mark z x i a) (mark z' y j b) = 0 := by
  rw [band_expand,total_at]
  apply sum_vanish; intro l
  by_cases h : z.1 = z'.1
  · have d := (path_on s f w l.val z.2 z'.2 x y).2 (fun t => e ⟨h,l,t⟩)
    simp [crossing,mark,cell,d]
  · simp [crossing,mark,cell,h]

abbrev Tag := Colour × Bool
abbrev Word (n : Nat) := Bool × Bits n
abbrev Row (β α : Type) (n : Nat) := ((β × α × Colour) × Bool) × Word n

def address (z : β × α) (x : Tag) (i : Word n) : Row β α n :=
  mark z x.1 i.1 (x.2 ^^ i.1,i.2)

abbrev Small (n : Nat) := Word n → Word n → Int

def slice (M : Mat (Row β α n)) (z z' : β × α) (x y : Tag) : Small n :=
  fun i j => M (address z x i) (address z' y j)

/-- F and K are the two signs on one triangular graph, zero if p fails. -/
def Together (p : Prop) (e : Int) (F K : Small n) :=
  (∃ t : Tree (n+1), ∀ i j : Word n, On (p ∧ act (n+1) t i = j) (F i j)) ∧
  ∀ i j, K i j = e * F i j

theorem absent {F K : Small n} {p : Prop} {e : Int} (h : ¬p)
    (a : ∀ i j, F i j = 0) (b : ∀ i j, K i j = 0) : Together p e F K := by
  refine ⟨⟨idTree _,fun i j => ?_⟩,fun i j => by rw [b,a,Int.mul_zero]⟩
  simp [On,h,a]

theorem present {F K : Small n} {p : Prop} {e : Int} (h : p)
    (a : Tri (n+1) F) (b : ∀ i j, K i j = e * F i j) : Together p e F K := by
  obtain ⟨t,z⟩ := a
  exact ⟨⟨t,fun i j => (z i j).change (by simp [h])⟩,b⟩

theorem band_signs (w : α → Bool) {V : Fin r → A (Bits n)}
    (q : singleTime r f) (o : ∀ k, Ordered n (V k))
    (z z' : β × α) (x y : Tag) :
    ∃ e : Int, Sign e ∧ Together (hits r f z z') e
      (slice (crossBand β false f w V) z z' x y) (slice (crossBand β true f w V) z z' x y) := by
  by_cases h : hits r f z z'
  · obtain ⟨u,k,b⟩ := h
    obtain ⟨d,p,a⟩ := read_band false w V q z z' x.1 y.1 u k b
    obtain ⟨d',p',a'⟩ := read_band true w V q z z' x.1 y.1 u k b
    have si : Sign (d*d') := by unfold Sign at *; grind
    refine ⟨d*d',si,present ⟨u,k,b⟩ ?_ ?_⟩
    · apply Tri.branch _ false
      · intro i
        simpa [slice,address,a] using
          (o k (x.2 ^^ i) (y.2 ^^ i)).signs (g:=fun _ _ => d) (fun _ _ => p)
      · intro i j t l ne
        simp [slice,address,a,show i ≠ j by simpa using ne]
    · intro i j
      simp only [slice,address,a,a']
      unfold Sign at p
      grind
  · exact ⟨1,.inl rfl,absent h (fun _ _ => miss_band false w V h _ _ _ _ _ _)
      (fun _ _ => miss_band true w V h _ _ _ _ _ _)⟩

end Skew.Quartic
