import FJ.Combinatorics.HadamardOrders.Triangular

/-! Leading bits, Cartesian products and the equal-width packet product. -/
namespace Skew
open Poly Tree Index
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
variable {n m a b h : Nat}

theorem Tri.branch (M : Bits (n+1) → Bits (n+1) → Int) (e : Bool)
    (fixed : ∀ i, Tri n (fun x y => M (i,x) (i ^^ e,y)))
    (zero : ∀ i j x y, (i ^^ e) ≠ j → M (i,x) (j,y) = 0) : Tri (n+1) M := by
  let f := fun i => Classical.choose (fixed i)
  refine ⟨(e,f),fun ⟨i,x⟩ ⟨j,y⟩ => ?_⟩
  have t := Classical.choose_spec (fixed i) x y
  change On (((i ^^ e,act n (f i) x) : Bool × Bits n) = (j,y)) _
  by_cases r : (i ^^ e) = j
  · subst j; exact t.change (by simp [f])
  · simp [On,r,zero i j x y r]

theorem Tri.bundle {F : Bits n → Bits n → Int} {G : Bits m → Bits m → Int}
    (p : Tri n F) (q : Tri m G) :
    Tri (m+n) (fun u v =>
      F (parts (m:=m) n u).1 (parts (m:=m) n v).1 *
      G (parts (m:=m) n u).2 (parts (m:=m) n v).2) := by
  obtain ⟨P,hP⟩ := p
  obtain ⟨Q,hQ⟩ := q
  refine ⟨extend n P (fun _ => Q),fun u v => ?_⟩
  dsimp only
  generalize fu : parts (m:=m) n u = s
  generalize fv : parts (m:=m) n v = t
  rcases s with ⟨x,y⟩
  rcases t with ⟨z,w⟩
  have xu := append_parts n (m:=m) u
  rw [fu] at xu
  rw [← xu,extend_act]
  refine ((hP x z).mul (hQ y w)).change ?_
  rw [← Prod.mk.injEq,← fv]
  constructor
  · intro h
    exact (congrArg (fun w : Bits n × Bits m => append n w.1 w.2) h).trans
      (append_parts n v)
  · intro h
    rw [← h,parts_append]

theorem Tri.unit (n : Nat) : Tri n (1 : Mat (Bits n)) := by
  refine ⟨idTree n, fun x y => (on_one x y).change ?_⟩
  rw [identity]

theorem Poly.Ordered.two {M : A (Bits n)} (P : Ordered n M) :
    Ordered (n+1) (Poly.two M) := by
  intro c d
  apply Tri.branch _ false
  · intro i
    simpa [Poly.two,change] using P c d
  · intro i j x y e
    simp at e
    simp [Poly.two,change,e]

theorem Poly.Ordered.bridge {F G : A (Bits n)} (P : Ordered n F) (Q : Ordered n G) (u : Bool) :
    Ordered n (Poly.bridge F G u) := by
  intro c d
  obtain ⟨p,hp⟩ := P c u
  obtain ⟨q,hq⟩ := Q u d
  refine ⟨comp n p q,fun x y => ?_⟩
  dsimp only at hp hq ⊢
  rw [compose,bridge_at,sum_single elems nodup (act n p x) (mem _)]
  · exact (hq _ _).scale ((hp x _).1 rfl)
  · intro z ne
    rw [(hp x z).2 (Ne.symm ne),Int.zero_mul]

def Labelled (n h : Nat) :=
  ∃ F : Fin h → A (Bits n), Normal F (2*h) ∧ ∀ t, Ordered n (F t)

theorem Poly.Normal.dec {α : Type} [Index α] {d e : DecidableEq α}
    {F : Fin h → Mat α} {k : Int} :
    @Normal α h _ d F k → @Normal α h _ e F k := by
  rw [Subsingleton.elim d e]; exact id

namespace Labelled

theorem plain {F : Fin h → A (Bits n)} (H : Normal F (2*h))
    (P : ∀ t, Ordered n (F t)) : Plain F :=
  ⟨H,fun t => ⟨(P t).hits,(P t).transpose.hits⟩⟩

theorem packet (H : Labelled n h) :
    ∃ P : Packet n h, P.Full ∧ ∀ t, Ordered n (P.matrix t) := by
  obtain ⟨F,L,M⟩ := H
  obtain ⟨P,p,e⟩ := packet_of_plain (plain L M)
  exact ⟨P,p,e.symm ▸ M⟩

theorem single (n : Nat) : Labelled n 1 := by
  refine ⟨_,(length_one (α:=Bits n)).1,fun t c d => ?_⟩
  exact (Tri.unit n).signs (g:=fun _ _ => w c d) (fun _ _ => w_sign c d)

theorem copy (H : Labelled n h) : Labelled (n+1) h := by
  obtain ⟨F,L,M⟩ := H
  refine ⟨fun i => Poly.two (F i),?_,fun i => (M i).two⟩
  have D := (plain L M).two.1
  exact D.dec

theorem widen (H : Labelled n h) (e : n ≤ m) : Labelled m h := by
  induction e with
  | refl => exact H
  | step _ ih => exact ih.copy

theorem product (P : Labelled n a) (Q : Labelled n b) : Labelled n (2*a*b) := by
  obtain ⟨F,H,L⟩ := P
  obtain ⟨G,K,M⟩ := Q
  obtain ⟨Z,T⟩ := product_exists F G
  refine ⟨Z,T.normal H K,fun t => ?_⟩
  obtain ⟨⟨j,c,i⟩,ht⟩ := ticket_unique t
  have e : stamp i c j = t := (ht _).mpr rfl
  rw [← e,T i c j]
  exact (L i).bridge (M j) c

end Labelled
end Skew
