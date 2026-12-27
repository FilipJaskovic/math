import FJ.Combinatorics.HadamardOrders.Growth
import FJ.Combinatorics.HadamardOrders.MaskGram
import FJ.Combinatorics.HadamardOrders.Doubling

/-! The leading mask chooses the two colours. Each following mask
chooses one point of the triangular graph in those colours. -/
namespace Skew.Growth
open Poly Tree Split Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
variable {n h k v : Nat} {r : Int} {α : Type} [Index α] [DecidableEq α]

theorem unique_hit {A : Masks (Bits n) α k r} (H : Picks n A)
    {M : Poly.A (Bits n)} (P : Ordered n M) (x y : J × α) :
    ∃ i j, ∀ a b, On (a = i ∧ b = j) ((colour.product A).B a b x y * M a b) := by
  obtain ⟨c,d',g⟩ := chosen x.1 y.1
  obtain ⟨p,z⟩ := P c d'
  dsimp only at z
  obtain ⟨s,w⟩ := H p x.2 y.2
  refine ⟨(c,s),(d',act n p s),fun ⟨a,u⟩ ⟨b,v⟩ => ?_⟩
  change On _ (d a b x.1 y.1 * A.B u v x.2 y.2 * M (a,u) (b,v))
  by_cases e : a = c ∧ b = d'
  · rcases e with ⟨rfl,rfl⟩
    by_cases q : act n p u = v
    · subst v
      exact (((g _ _).mul (w u)).mul (z _ _)).change (by simp; grind)
    · rw [(z u v).2 q,Int.mul_zero]
      simp only [On,Prod.mk.injEq]; grind
  · rw [(g a b).2 e,Int.zero_mul,Int.zero_mul]
    simp only [On,Prod.mk.injEq]; grind

variable (P : Packet n h) (A : Masks (Bits n) α k r)

def star (e : h+1 ≤ v) := (colour.product A).weave (P.eval e)

theorem star_on (H : Picks n A) (L : ∀ i, Ordered n (P.matrix i))
    (e : h+1 ≤ v) (x y : J × α) (s t : Fin v) :
    On (1 ≤ delta s t ∧ delta s t < h+1) (star P A e (x,s) (y,t)) := by
  constructor
  · intro l
    let i : Fin h := ⟨delta s t - 1,by omega⟩
    have d : delta s t = i.val+1 := (Nat.sub_add_cancel l.1).symm
    obtain ⟨a,b,g⟩ := unique_hit H (L i).transpose x y
    apply (colour.product A).at_one (P.eval e) x y s t a b
    · change Sign (_ * cyclic e (P.V b a) s t)
      rw [cyclic_in e _ s t i d]
      exact (g _ _).1 ⟨rfl,rfl⟩
    · intro u v bad
      change _ * cyclic e (P.V v u) s t = 0
      rw [cyclic_in e _ s t i d]
      exact (g _ _).2 bad
  · intro ne
    exact (colour.product A).vanish (P.eval e) x y s t
      (fun a b => cyclic_out e _ s t ne)

theorem star_fits (H : Picks n A) (L : ∀ i, Ordered n (P.matrix i))
    (e : v = 2*h+1) :
    ((colour.product A).frames v).Fits (star P A (v:=v) (by omega)) := by
  refine ⟨(colour.product A).weave_skew _,(colour.product A).weave_sym _,?_⟩
  intro ⟨x,s⟩ ⟨y,t⟩
  change Duel (s ≠ t) _ _
  have f := star_on P A H L (by omega) x y s t
  have g := star_on P A H L (by omega) y x t s
  constructor
  · intro ne
    have a := delta_flip s t ne
    have b := delta_bounds s t
    have c := delta_bounds t s
    by_cases l : delta s t ≤ h
    · exact .inl ⟨f.1 (by omega),g.2 (by omega)⟩
    · exact .inr ⟨f.2 (by omega),g.1 (by omega)⟩
  · intro eq
    have b := delta_bounds s t
    have c := delta_bounds t s
    exact ⟨f.2 (by omega),g.2 (by omega)⟩

theorem star_gram (e : h+1 ≤ v) :
    star P A e * (star P A e)ᵀ = (16*r*(2*h)) •ₘ 1 := by
  apply (colour.product A).gram (a:=2*h)
  intro i j
  have z := P.rows_eval e i j
  refine Eq.trans ?_ (z.trans ?_)
  · ext x y
    rw [total_at,bsum_at,← bit_sum]
    rfl
  · congr 1 <;> apply Subsingleton.elim

theorem build (H : Picks n A) (L : ∀ i, Ordered n (P.matrix i)) (c : r = k) :
    Amicable (16*(32*k)*(2*h+1)) := by
  apply ((colour.product A).frames (2*h+1)).finish (star_fits P A H L rfl) rfl
  rw [star_gram]
  congr 1
  simp [c]; grind

end Skew.Growth

namespace Skew
open Growth Poly

theorem Packet.triangular_amicable {n h : Nat} (P : Packet n h)
    (L : ∀ i, Ordered n (P.matrix i)) :
    Amicable (2^(4*(n+1)+6)*(2*h+1)) := by
  obtain ⟨α,ix,de,r,hr,A,p,_⟩ := supply n
  letI : Index α := ix
  letI : DecidableEq α := de
  have e := Growth.build P A p L hr
  rw [show 4*(n+1)+6 = 9+(4*n+1) by omega,Nat.pow_add]
  rwa [← Nat.mul_assoc 16 32] at e

theorem Derives.amicable {p : Bool} {b h t : Nat} (D : Derives p b h)
    (ht : min (5*b+4) (4*b+6) ≤ t) : Amicable (2^t*(2*h+1)) := by
  obtain ⟨P,_,g⟩ := D.triangular
  by_cases q : 5*b+4 ≤ t
  · have e := P.amicable
    rw [Nat.sub_add_cancel D.positive.1] at e
    exact e.raise q
  have e := P.triangular_amicable g
  rw [Nat.sub_add_cancel D.positive.1] at e
  exact e.raise (by omega)

#print axioms Derives.amicable
end Skew
