import FJ.Combinatorics.HadamardOrders.Orders
/-! The multiplicative group of a finite commutative domain is cyclic. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

theorem maximal (P : Nat → Prop) {n : Nat} (h : ∃ a, a ≤ n ∧ P a) :
    ∃ a, a ≤ n ∧ P a ∧ ∀ b, b ≤ n → P b → b ≤ a := by
  induction n with
  | zero =>
    obtain ⟨a,ha,pa⟩ := h
    exact ⟨a,ha,pa,by intros; omega⟩
  | succ n ih =>
    by_cases hn : P (n+1)
    · exact ⟨_,Nat.le_refl _,hn,fun _ e _ => e⟩
    obtain ⟨a,ha,pa⟩ := h
    have la : a ≤ n := by
      have : a ≠ n+1 := fun e => hn (e ▸ pa)
      omega
    obtain ⟨b,hb,pb,t⟩ := ih ⟨a,la,pa⟩
    refine ⟨b,by omega,pb,fun c hc pc => t c ?_ pc⟩
    have : c ≠ n+1 := fun e => hn (e ▸ pc)
    omega

variable {F : Type} [CommRing F] [Domain F] {x : F} {a : Nat}

theorem repeat_eq {i j : Nat} (hx : x ≠ 0) (e : x ^ i = x ^ j) (h : i ≤ j) :
    x ^ (j-i) = 1 := by
  apply cancel (pow_ne hx i)
  rw [← Semiring.pow_add,Nat.add_sub_of_le h,Semiring.mul_one,e]

private theorem powers_distinct (hx : x ≠ 0)
    (hn : ∀ n : Nat, 0 < n → n < a → x ^ n ≠ 1) {i j : Nat}
    (hi : i < a) (hj : j < a) (e : x ^ i = x ^ j) : i = j := by
  by_cases h : i < j
  · exact False.elim (hn (j-i) (by omega) (by omega) (repeat_eq hx e (by omega)))
  by_cases k : j < i
  · exact False.elim (hn (i-j) (by omega) (by omega) (repeat_eq hx e.symm (by omega)))
  omega

private theorem powers_list (hx : x ≠ 0)
    (hn : ∀ n : Nat, 0 < n → n < a → x ^ n ≠ 1) :
    (0 :: (List.range a).map (fun i => x ^ i)).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_,distinct_image List.nodup_range
    (fun _ hi _ hj => powers_distinct hx hn (List.mem_range.mp hi) (List.mem_range.mp hj))⟩
  intro h; obtain ⟨i,_,e⟩ := List.mem_map.mp h; exact pow_ne hx i e

theorem first_return (hx : x ≠ 0) (ha : 0 < a) (e : x ^ a = 1)
    (hn : ∀ n : Nat, 0 < n → n < a → x ^ n ≠ 1) : Order x a := by
  refine ⟨hx,ha,fun n => ?_⟩
  have t : x ^ n = x ^ (n % a) := by
    calc
      _ = x ^ (n%a+a*(n/a)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [Semiring.pow_add, pow_times, e, Semiring.one_pow, Semiring.mul_one]
  rw [t,Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    exact Classical.byContradiction fun ne => hn _ (Nat.pos_of_ne_zero ne) (Nat.mod_lt n ha) h
  · intro h; rw [h, Semiring.pow_zero]

theorem some_order {a : Nat} (hx : x ≠ 0) (ha : 0 < a) (e : x ^ a = 1) : ∃ n, Order x n := by
  by_cases h : ∃ n, 0 < n ∧ n < a ∧ x ^ n = 1
  · obtain ⟨n,hp,_,z⟩ := h
    exact some_order hx hp z
  exact ⟨a,first_return hx ha e (fun n hp lt z => h ⟨n,hp,lt,z⟩)⟩
termination_by a

theorem Order.no_return (h : Order x a) (n : Nat) (p : 0 < n) (l : n < a) :
    x ^ n ≠ 1 := by
  intro e; have := Nat.le_of_dvd p ((h.returns n).mp e); omega

theorem Order.injective (h : Order x a) {i j : Nat}
    (hi : i < a) (hj : j < a) (e : x ^ i = x ^ j) : i = j :=
  powers_distinct h.nonzero h.no_return hi hj e

theorem Order.reduce (h : Order x a) (n : Nat) : x ^ n = x ^ (n % a) := by
  calc
    _ = x ^ (n%a+a*(n/a)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [Semiring.pow_add,pow_times,h.last,Semiring.one_pow,Semiring.mul_one]

theorem Order.eq_iff (h : Order x a) (i j : Nat) :
    x ^ i = x ^ j ↔ i % a = j % a := by
  rw [h.reduce i,h.reduce j]
  exact ⟨h.injective (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos),congrArg (fun t => x ^ t)⟩

theorem Order.invert (h : Order x a) : ∃ y, x * y = 1 := by
  have p := h.pos
  exact ⟨x ^ (a-1),by rw [CommSemiring.mul_comm,← Semiring.pow_succ,
    show a-1+1=a by omega,h.last]⟩

variable [Index F]

private theorem count_powers (hx : x ≠ 0)
    (hn : ∀ n : Nat, 0 < n → n < a → x ^ n ≠ 1) : a+1 ≤ size F := by
  have t := (powers_list hx hn).length_le_of_subset (l₂:=elems) (fun _ _ => mem _)
  simpa only [List.length_cons,List.length_map,List.length_range,size] using t

theorem order_exists (hx : x ≠ 0) : ∃ n, Order x n := by
  apply Classical.byContradiction
  intro h
  have t := count_powers (a:=size F) hx
    (fun _ hp _ e => h (some_order hx hp e))
  omega

theorem inv_exists (hx : x ≠ 0) : ∃ y, x*y = 1 := by
  obtain ⟨n,g⟩ := order_exists hx
  exact g.invert

theorem Order.bound (h : Order x a) : a+1 ≤ size F :=
  count_powers h.nonzero h.no_return

theorem Order.generate (h : Order x a) (e : size F = a+1) {y : F} (hy : y ≠ 0) :
    ∃ i : Nat, i < a ∧ x ^ i = y := by
  have t := contains_all _ (powers_list h.nonzero h.no_return)
    (by simp only [List.length_cons,List.length_map,List.length_range,e,Nat.le_refl]) y
  obtain ⟨i,l,p⟩ := List.mem_map.mp ((List.mem_cons.mp t).resolve_left hy)
  exact ⟨i,List.mem_range.mp l,p⟩

theorem primitive (F : Type) [CommRing F] [Domain F] [Index F] :
    ∃ x : F, Order x (size F-1) := by
  obtain ⟨k,s⟩ := order_exists (F:=F) Domain.nz
  have sk := s.bound
  obtain ⟨a,_,⟨x,h⟩,max⟩ := maximal (fun a => ∃ x : F, Order x a)
    (n:=size F) ⟨k,by omega,1,s⟩
  have all : ∀ y : F, y ≠ 0 → y ^ a = 1 := by
    intro y hy
    obtain ⟨b,w⟩ := order_exists hy
    obtain ⟨z,n,t,da,db⟩ := h.common w
    have bnd := t.bound
    have fa := max n (by omega) ⟨z,t⟩
    have af := Nat.le_of_dvd t.pos da
    exact (w.returns _).mpr (show b ∣ a by rwa [show a = n by omega])
  classical
  have le : size F-1 ≤ a := by
    have r := (Monic.minus_one (F:=F) h.pos).roots (elems.erase 0)
      (List.Nodup.erase _ nodup) (fun y hy => by
        have hn : y ≠ 0 := fun e => (nodup (α:=F)).not_mem_erase (e ▸ hy)
        rw [all y hn]; grind)
    rw [List.length_erase_of_mem (mem _)] at r
    exact r
  have lb := h.bound
  exact ⟨x,by rwa [show size F-1 = a by omega]⟩

theorem norm_one {y : F} (hy : y ≠ 0) : y ^ (size F-1) = 1 := by
  obtain ⟨x,h⟩ := primitive F
  have p := h.bound
  obtain ⟨i,_,rfl⟩ := h.generate (by omega) hy
  rw [← pow_times, Nat.mul_comm, pow_times, h.last, Semiring.one_pow]

end Skew.Singer
