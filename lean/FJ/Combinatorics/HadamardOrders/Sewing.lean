import FJ.Combinatorics.HadamardOrders.FrameSigns

/-! From zero-extended pieces covering the edges of a complete
multipartite graph to integer matrices of the final amicable order. -/
namespace Skew.Fitting
open Quartic Index Poly Numbering Opposite Block Tree
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {ι β κ : Type} [Index ι] [Index β] [DecidableEq β] [Index κ] [DecidableEq κ]
  {n v : Nat} {s : Int}

abbrev Names (κ : Type) := (κ × Tag) × κ
abbrev Site (κ : Type) (v : Nat) := κ × Fin v

def unequal (x y : Site κ v) := x.2 ≠ y.2

def focus (f : ι → Names κ) (i : ι) (x : Fin v) : Site κ v × Tag :=
  ((f i |>.1.1,x),(f i).1.2)

def code (f : ι → Names κ) (x : (ι × Word n) × Fin v) :
    Place (Site κ v) n × κ :=
  ((focus f x.1.1 x.2,x.1.2),(f x.1.1).2)

theorem code_unique {f : ι → Names κ} (h : Unique f) :
    Unique (code (n:=n) (v:=v) f) := by
  rintro ⟨⟨⟨⟨a,x⟩,b⟩,i⟩,c⟩
  obtain ⟨j,e⟩ := h ((a,b),c)
  refine ⟨((j,i),x),fun ⟨⟨k,u⟩,y⟩ => ?_⟩
  simp only [code,focus,Prod.mk.injEq,← e k]
  grind

variable {p : Place (Site κ v) n → β → Bool} {A B : β → Mat (Place (Site κ v) n)}
  {L : LocalFrames.Frame (Place (Site κ v) n) κ β} {f : ι → Names κ}

def sewn (f : ι → Names κ) (L : LocalFrames.Frame (Place (Site κ v) n) κ β)
    (A : β → Mat (Place (Site κ v) n)) : ArrayOn ι (n+1) v :=
  fun i j => atSite (Poly.change (code f) (LocalFrames.glue L L A)) i j

theorem sewn_gram (h : Unique f) (l : LocalFrames.Local p L) (a : Weighted p A s) :
    Gram (sewn f L A) ((size κ:Int)*size κ*s) := by
  intro i j
  change ι × Word n at i j
  let R := Poly.change (code (n:=n) f) (LocalFrames.glue L L A)
  have g : atSite (R*Rᵀ) i j =
      atSite (((size κ:Int)*size κ*s) •ₘ (1 : Mat ((ι × Word n) × Fin v))) i j :=
    congrArg (fun M => atSite M i j) (Numbering.rows (code_unique h) (seen_rows l a))
  simp only [site_mul,site_tr,site_scale,site_one] at g
  refine Eq.trans g ?_
  split <;> split <;> first | rfl | exact scale_zero _ | contradiction

def emptyWord : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false,emptyWord n)

noncomputable def negative (A B : Small n) := decide (∀ i j, B i j = -A i j)

theorem test {q : Prop} {d : Int} {U V : Small n}
    (h : Together q d U V) (z : Sign d) (x : q) :
    negative U V = true ↔ d = -1 := by
  simp only [negative,decide_eq_true_eq]
  constructor
  · intro j
    obtain ⟨t,a⟩ := h.1
    let i : Word n := emptyWord (n+1)
    let k : Word n := act (n+1) t i
    have v := (a i k).1 ⟨x,rfl⟩
    have r := j i k
    rw [h.2] at r
    unfold Sign at *
    grind
  · intro e i j; rw [h.2,e,Int.neg_one_mul]

theorem test_sign {q : Prop} {d : Int} {U V : Small n}
    (h : Together q d U V) (z : Sign d) (i j : Word n) :
    V i j = if negative U V then -U i j else U i j := by
  by_cases x : q
  · rw [h.2]
    have a := test h z x
    unfold Sign at z
    split <;> grind
  · obtain ⟨t,g⟩ := h.1
    rw [h.2,(g i j).2 (by simp [x])]
    simp

noncomputable def ratio (P Q : ArrayOn ι (n+1) v) : Choice ι v :=
  fun i j x y => negative (n:=n) (fun u w => P (i,u) (j,w) x y)
      (fun u w => Q (i,u) (j,w) x y)

theorem sewn_signs (f : ι → Names κ) (l : LocalFrames.Local p L)
    (g : Board p A B s unequal) :
    OppositeSigns (sewn f L A) (sewn f L B) (ratio (sewn f L A) (sewn f L B)) := by
  constructor
  · intro i j x y
    obtain ⟨_,_,u,_⟩ := seen_opposed l g (focus f i x) (focus f j y) (f i).2 (f j).2
    exact u.1
  · intro i j x y ne
    obtain ⟨d,z,u,w⟩ := seen_opposed l g (focus f i x) (focus f j y) (f i).2 (f j).2
    have a := test u z ne
    have b := test w (by unfold Sign at *; omega) ne
    change negative (seen A L (focus f i x) (focus f j y) (f i).2 (f j).2)
      (seen B L (focus f i x) (focus f j y) (f i).2 (f j).2) ≠
      negative (seen A L (focus f j y) (focus f i x) (f j).2 (f i).2)
      (seen B L (focus f j y) (focus f i x) (f j).2 (f i).2)
    unfold Sign at z
    grind
  · intro i j x y a b
    obtain ⟨_,z,u,_⟩ := seen_opposed l g (focus f i x) (focus f j y) (f i).2 (f j).2
    exact test_sign u z a b

theorem assembled {h k : Nat} (e : v = 2*h+1) (r : size κ = 2^k)
    (l : LocalFrames.Local p L) (g : Board p A B (32*((v:Int)-1)) unequal) :
    Amicable (16*(2^(10*(k+3))*2^(4*(n+1)+1))*v) := by
  have c : size (Bits (2*(k+2)+1)) = size (Names κ) := by
    rw [bit_count,show 2*(k+2)+1 = k+5+k by omega,Nat.pow_add,Nat.pow_add]
    simp only [Names,Tag,Colour,size_prod,size_fin,r,show size Bool = 2 by rfl]
  obtain ⟨f,z⟩ := renumber c
  have v0 : (size κ:Int)*size κ*(32*((v:Int)-1)) = 2^(2*(k+2)+1)*((v:Int)-1) := by
    rw [r,Int.natCast_pow,show ((2:Nat):Int) = 2 by rfl,show 2*(k+2)+1 = k+5+k by omega,
      Int.pow_add,Int.pow_add]
    grind
  have u := sewn_gram z l g.left
  have w := sewn_gram z l g.right
  rw [v0] at u w
  exact Opposite.amicable e u w (sewn_signs f l g)

end Skew.Fitting
