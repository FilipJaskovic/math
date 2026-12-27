import FJ.Combinatorics.MaximalDeterminants.DyadicDesign

/-! The retained matrix has positive products in each orientation.
The conclusions include the intersections of the selected lines. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {I : List α} {J : List β} {A : Matrix α β} {n : Nat}

/-- A regular design with the precise products needed for a corner deletion. -/
structure RegularSeed (I : List α) (J : List β) (A : Matrix α β) (v n : Nat) (s : Rat) : Prop where
  rows : I.Nodup
  cols : J.Nodup
  count : I.length = v
  count' : J.length = v
  entries : Signs A I J
  gramEq : RankOneGram I J A (v-1)
  dual : RankOneGram J I (transpose A) (v-1)
  margins : ∀ i ∈ I, rowSum J A i = s
  margins' : ∀ j ∈ J, colSum I A j = s
  norm : s*s = 2*v-1
  removeRows : ∃ K, Cut A I J K n (-1)
  removeCols : ∃ L, Cut (transpose A) J I L n (-1)
  products : ∀ i ∈ I, rowSign J A i = -1
  products' : ∀ j ∈ J, rowSign I (transpose A) j = -1

theorem RegularSeed.retained {s : Rat} {v : Nat} (h : RegularSeed I J A v n s) :
    ∃ (K : List α) (L : List β),
      Cut A I J K n (-1) ∧ Cut (transpose A) J I L n (-1) ∧
      Cut A I J (rest I K) (v-n) 1 ∧ Cut (transpose A) J I (rest J L) (v-n) 1 := by
  obtain ⟨K,x⟩ := h.removeRows
  obtain ⟨L,y⟩ := h.removeCols
  have a := x.remaining h.rows (.inr rfl) h.products'
  have b := y.remaining h.cols (.inr rfl) h.products
  rw [h.count] at a
  rw [h.count'] at b
  exact ⟨K,L,x,y,a,b⟩

namespace Design

private def decRows (γ : Type) [DecidableEq γ] : DecidableEq (Row γ) := inferInstance

local instance repeatedRows (γ : Type) [DecidableEq γ] : DecidableEq (Row (twice γ)) :=
  decRows (twice γ)

private def decColumns (γ : Type) [DecidableEq γ] : DecidableEq (Column γ) := inferInstance

local instance repeatedColumns (γ : Type) [DecidableEq γ] : DecidableEq (Column (twice γ)) :=
  decColumns (twice γ)

theorem regular_seed {B : Matrix α α} (h : SkewCore I B) (d : I.Nodup) (p : 3 ≤ I.length)
    (r : 9 ≤ n) (u : n ≤ order (domain I).length) (v : n%2 = 1)
    (z : order (domain I).length - n ∉ [2,6,10]) :
    let V := domain I
    RegularSeed (rows V) (columns V) (matrix (twiceCore B)) (order V.length) n (2*V.length+1) := by
  have a : (domain I).length = 4*I.length+3 := by unfold domain; rw [double_size,double_size]; omega
  have b := twice_skew h d
  have c := double_unique (double_unique d)
  have f := full_products b c (by omega)
  have g := design_dual b c (by omega)
  have e := (deletion_iff h d p n).mpr ⟨r,u,v,z⟩
  have m : (order (domain I).length : Rat)-1 =
      2*((domain I).length : Rat)*((domain I).length+1) := by
    simp only [order,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]; grind
  refine ⟨row_unique c,col_unique c,row_count _,col_count _,signs b,
    m.symm ▸ design_gram b c,m.symm ▸ g.1,margin b c,g.2,?_,e.1,e.2,f.1,f.2⟩
  grind

/-- All dyadic parameters, with the full admissible set of deletion sizes. -/
theorem dyadic_seed {t : Nat} (p : 4 ≤ t) (r : 9 ≤ n) (u : n ≤ order (2^t-1))
    (v : n%2 = 1) (z : order (2^t-1) - n ∉ [2,6,10]) :
    ∃ (α β : Type) (_ : DecidableEq α) (_ : DecidableEq β)
      (I : List α) (J : List β) (A : Matrix α β),
        RegularSeed I J A (order (2^t-1)) n (2*((2^t-1 : Nat) : Rat)+1) := by
  obtain ⟨γ,k,T,B,l,d,h⟩ := dyadic_core (t-2)
  letI := k
  have f : 2^2 ≤ 2^(t-2) := Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
  have a : (domain T).length = 2^t-1 := by
    have e : 2^t = 2^(t-2) * 2^2 := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
    unfold domain; rw [double_size,double_size]; omega
  rw [← a] at u z ⊢
  exact ⟨Row (twice γ),Column (twice γ),inferInstance,inferInstance,_,_,_,regular_seed h d (by omega) r u v z⟩

end Design
end FJ.MaxDet
