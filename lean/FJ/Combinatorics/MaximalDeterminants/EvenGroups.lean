import FJ.Combinatorics.MaximalDeterminants.ShortProducts

/-! No small constant selection has a finite group of odd size. -/

namespace FJ.MaxDet.Design

variable {α : Type} [DecidableEq α] {I : List α} {B : Matrix α α} {s : Rat}
  {T : List (Item α)}

def active (I : List α) (T : List (Item α)) :=
  I.filter (fun i => decide (slice T block (some i) ≠ []))

theorem active_sub (I : List α) (T : List (Item α)) : active I T ⊆ I :=
  fun _ h => (List.mem_filter.mp h).1

theorem Selection.odd_budget (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : 12 ≤ I.length) (t : T.length ≤ 10) :
    (slice T block none).length + (oddFinite I T).length * 3 ≤ T.length := by
  let L := (oddFinite I T).map some
  have g : (oddFinite I T).Nodup := d.filter _
  have u : (none :: L).Nodup := List.nodup_cons.mpr ⟨by simp [L],nodup_map (by simp) g⟩
  have p := subset_length (parts_sub T (none::L) block) (parts_unique u a.uniq block)
  rw [List.flatMap_cons,List.length_append] at p
  have y : ∀ i ∈ L, 3 ≤ (slice T block i).length := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,e⟩ := List.mem_filter.mp hj
    have q := of_decide_eq_true e
    have w := a.no_single h d (by rw [length_extend]; omega) _ (vertex_mem.mpr b)
    omega
  have f := flat_min L (slice T block) 3 y
  rw [show L.length = _ from List.length_map _] at f
  omega

theorem Selection.active_budget (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (l : 12 ≤ I.length) (t : T.length ≤ 10) : (active I T).length ≤ 5 := by
  have g : (active I T).Nodup := d.filter _
  have f := parts_count (nodup_map (f := some) (by simp) g) a.uniq block 2 (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,e⟩ := List.mem_filter.mp hj
    have q := of_decide_eq_true e
    have w := a.no_single h d (by rw [length_extend]; omega) _ (vertex_mem.mpr b)
    have z : (slice T block (some j)).length ≠ 0 := fun p => q (List.eq_nil_of_length_eq_zero p)
    omega)
  rw [List.length_map] at f; omega

theorem Selection.odd_empty (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (o : I.length%4 = 3) (l : 12 ≤ I.length) (t : T.length ≤ 10) (neg : s = -1 → T.length ≤ 7) :
    oddFinite I T = [] := by
  have p := a.odd_budget h d l t
  have q : (oddFinite I T).length ≤ 2 := by
    by_cases z : (oddFinite I T).length ≤ 2
    · exact z
    have b : (oddFinite I T).length = 3 := by omega
    have ne := a.no_single h d (by rw [length_extend]; omega) none (star_mem _)
    have u := List.eq_nil_of_length_eq_zero (show (slice T block none).length = 0 by omega)
    have g := a.reduce h d o (star_mem _)
    have eq (i : α) : gate B none (some i) = -1 := by rw [gate,δ_zero (by simp),complete]; grind
    rw [u,prod_nil,Rat.mul_one,prod_congr (fun i _ => eq i),prod_const,b,neg_pow] at g
    have z := neg (by simpa using g)
    omega
  obtain ⟨x,y,z⟩ := weak_products h d (-1) (.inr rfl)
  have f : (active I T).Nodup := d.filter _
  have g : (oddFinite I T).Nodup := d.filter _
  have u : oddFinite I T ⊆ I := fun _ hi => (List.mem_filter.mp hi).1
  refine short_product d f (active_sub _ _) l (a.active_budget h d l t) g u q a.sign x y z ?_
  intro i hi m
  have e : slice T block (some i) = [] :=
    Classical.byContradiction (fun n => m (List.mem_filter.mpr ⟨hi,decide_eq_true n⟩))
  have b := a.reduce h d o (vertex_mem.mpr hi)
  rw [e,prod_nil,Rat.mul_one] at b
  refine Eq.trans ?_ b.symm
  exact prod_congr fun j hj => by rw [gate_finite h hi (u hj)]; grind

theorem Selection.empty_forces (a : Selection I B T s) (h : SkewCore I B) (d : I.Nodup)
    (o : I.length%4 = 3) (l : 12 ≤ I.length) (t : T.length ≤ 10) (neg : s = -1 → T.length ≤ 7) :
    s = 1 ∧ (∀ b ∈ extend I, prod (slice T block b) direction = 1) ∧
      (∀ i ∈ I, (slice T block (some i)).length%2 = 0) := by
  have e := a.odd_empty h d o l t neg
  have g (b : Option α) (hb : b ∈ extend I) : s * prod (slice T block b) direction = 1 := by
    rw [a.reduce h d o hb,e,prod_nil]
  obtain ⟨b,hb,u⟩ := inactive (extend_unique d) block (T := T) (by rw [length_extend]; omega)
  have z : slice T block b = [] := by exact List.filter_eq_nil_iff.mpr (fun x hx => by simpa using u x hx)
  have r := g b hb
  rw [z,prod_nil,Rat.mul_one] at r
  refine ⟨r,fun x hx => by simpa only [r,Rat.one_mul] using g x hx,?_⟩
  intro i hi
  have f : i ∉ oddFinite I T := by simp [e]
  simp [oddFinite,hi] at f; omega

end FJ.MaxDet.Design
