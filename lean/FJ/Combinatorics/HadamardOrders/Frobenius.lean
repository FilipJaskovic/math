import FJ.Combinatorics.HadamardOrders.NormForm
/-! Compute the Frobenius on the quadratic extension by factoring
X^q-X over the base field. No binomial coefficients are required. -/
namespace Skew.Singer
open Lean.Grind Index
set_option linter.unusedSectionVars false

variable {F : Type} [CommRing F] [Domain F]

theorem Monic.factor {n : Nat} {f : F → F} (h : Monic n f) (l : List F)
    (len : l.length = n) (nd : l.Nodup) (r : ∀ a ∈ l, f a = 0) (z : F) :
    f z = (l.map (fun x => z - x)).prod := by
  induction l generalizing n f with
  | nil =>
    simp at len; subst n; cases h; simp
  | cons a l ih =>
    rw [List.length_cons] at len; subst n
    obtain ⟨q,hq,e⟩ := h.divide a
    obtain ⟨na,nd⟩ := List.nodup_cons.mp nd
    have ra := r a (by simp)
    have root : ∀ b ∈ l, q b = 0 := by
      intro b hb
      have rb := r b (List.mem_cons_of_mem _ hb)
      have ba : b ≠ a := fun e => na (e ▸ hb)
      apply cancel (sub_ne ba)
      rw [← e b,rb,ra]; grind
    rw [List.map_cons,List.prod_cons,← ih hq rfl nd root,← e z,ra]; grind

theorem Monic.frobenius {n : Nat} (h : 1 < n) :
    Monic n (fun x : F => x ^ n - x) := by
  cases n with
  | zero => omega
  | succ k =>
    have e : (fun x : F => x ^ (k+1) - x) = fun x => x * (x ^ k - 1) + 0 := by
      funext x; rw [Semiring.pow_succ]; grind
    rw [e]; exact (minus_one (by omega)).step _

variable [Index F]

theorem card_gt (F : Type) [CommRing F] [Domain F] [Index F] : 1 < size F := by
  obtain ⟨k,g⟩ := order_exists (F:=F) Domain.nz
  have := g.bound
  have := g.pos
  omega

namespace Ext
variable {c : F} [NonSquare c]

private theorem factor (z : Ext c) (a : F) :
    z ^ size F - z = ((elems (α:=F)).map (fun b => z - base (b+a))).prod := by
  let l := (elems (α:=F)).map (fun b => base (c:=c) (b+a))
  have nd : l.Nodup := distinct_image nodup (fun i _ j _ e => by
    have t := base_inj e; grind)
  have r : ∀ x ∈ l, x ^ size F - x = 0 := by
    intro x h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    rw [← base_pow,field_pow]; grind
  have t := (Monic.frobenius (F:=Ext c) (card_gt F)).factor l
    (by rw [show l = _ from rfl, List.length_map]; rfl) nd r z
  simpa only [l,List.map_map,Function.comp_def] using t

theorem shift (z : Ext c) (a : F) : (z + base a) ^ size F = z ^ size F + base a := by
  have t := factor (z + base a) a
  have e : (fun b : F => z + base a - base (b+a)) = (fun b => z - base (b+0)) := by
    funext b; rw [base_add,Semiring.add_zero]; grind
  rw [e,← factor z 0] at t
  grind

theorem fixed {z : Ext c} (h : z ^ size F = z) : z = base z.re := by
  let l := (elems (α:=F)).map (base (c:=c))
  have nd : l.Nodup := distinct_image nodup (fun _ _ _ _ => base_inj)
  by_cases hz : z ∈ l
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have t := (Monic.frobenius (F:=Ext c) (card_gt F)).roots (z :: l)
    (List.nodup_cons.mpr ⟨hz,nd⟩) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · rw [h]; grind
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
      rw [← base_pow,field_pow]; grind)
  simp only [l,List.length_cons, List.length_map,size] at t
  omega

theorem pure (z : Ext c) (h : z.re = 0) : z ^ size F = -z := by
  by_cases hz : z ^ size F = z
  · have eq := fixed hz
    rw [h,base_zero] at eq
    rw [hz,eq]; grind
  have sq : z*z = base (z*z).re := by
    apply ext
    · rfl
    simp [h]; grind
  have t : z ^ size F * z ^ size F = z*z := by
    rw [← CommSemiring.mul_pow,sq,← base_pow,field_pow]
  apply cancel (sub_ne hz)
  grind

theorem frobenius (z : Ext c) : z ^ size F = conj z := by
  let u : Ext c := ⟨0,z.im⟩
  have d : z = u + base z.re := by
    apply ext <;> simp [u] <;> grind
  calc
    _ = (u+base z.re) ^ size F := congrArg (· ^ size F) d
    _ = -u + base z.re := by rw [shift,pure u rfl]
    _ = _ := by apply ext <;> simp [u] <;> grind

theorem scalar_step (z : Ext c) : z ^ (size F+1) = base (norm z) := by
  rw [Semiring.pow_succ,frobenius,CommSemiring.mul_comm,norm_base]

end Ext
end Skew.Singer
