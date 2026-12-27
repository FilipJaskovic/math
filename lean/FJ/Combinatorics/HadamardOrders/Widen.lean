import FJ.Combinatorics.HadamardOrders.Product

/-! Full packet support, direct sums and the seed at log-width one. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {h a b : Nat} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def Hits (M : A α) : Prop :=
  ∀ c d x, ∃ y, ∀ z, On (z = y) (M (c,x) (d,z))

def Plain (F : Fin h → A α) : Prop :=
  Normal F (2*h) ∧ ∀ i, Hits (F i) ∧ Hits (F i)ᵀ

theorem Matching.hits {M : Coeff α} (P : Matching M) : Hits M := by
  rintro c d ⟨p,x⟩
  obtain ⟨y,a,hy⟩ := P c d x
  exact ⟨(p ^^ a,y),fun ⟨q,z⟩ => (hy p q z).change (by simp)⟩

theorem bridge_hits {F G : A α} (H : Hits F) (L : Hits G) (u : Bool) :
    Hits (bridge F G u) := by
  intro c d x
  obtain ⟨y,hy⟩ := H c u x
  obtain ⟨z,hz⟩ := L u d y
  refine ⟨z,fun t => ?_⟩
  rw [bridge_at,sum_single elems nodup y (mem y)]
  · exact (hz t).scale ((hy y).1 rfl)
  · intro r ne
    rw [(hy r).2 ne,Int.zero_mul]

theorem Plain.product {F : Fin a → A α} {G : Fin b → A α} (H : Plain F) (L : Plain G) :
    ∃ Z : Fin (2*a*b) → A α, Plain Z := by
  obtain ⟨Z,P⟩ := product_exists F G
  refine ⟨Z,P.normal H.1 L.1,fun t => ?_⟩
  obtain ⟨⟨j,c,i⟩,ht⟩ := ticket_unique t
  have e : stamp i c j = t := (ht _).mpr rfl
  rw [← e,P i c j,bridge_tr]
  exact ⟨bridge_hits (H.2 i).1 (L.2 j).1 c,bridge_hits (L.2 j).2 (H.2 i).2 c⟩

theorem scalar_tensor (a : Int) (X : Mat α) (Y : Mat β) :
    a •ₘ (X ⊗ Y) = (a •ₘ X) ⊗ Y := by ext; simp [Int.mul_assoc]

theorem tensor_scalar (a : Int) (X : Mat α) (Y : Mat β) :
    a •ₘ (X ⊗ Y) = X ⊗ (a •ₘ Y) := by ext; simp [Int.mul_left_comm]

theorem Normal.copy {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    Normal (fun i => (1 : Mat β) ⊗ F i) n := by
  intro φ
  simp only [cross,tr_tensor,tr_one,tensor_mul,one_mul,tensor_scalar,total_tensor]
  change (1 : Mat β) ⊗ cross F F φ = _
  rw [H,← tensor_scalar,tensor_one]

def two (M : A α) : Coeff α :=
  change (fun (c,p,x) => (p,c,x)) ((1 : Mat Bool) ⊗ M)

theorem two_tr (M : A α) : (two M)ᵀ = two Mᵀ := by
  have e : (two M)ᵀ =
      change (fun (c,p,x) => (p,c,x)) ((1 : Mat Bool) ⊗ M)ᵀ := rfl
  rw [e,tr_tensor,tr_one]; rfl

theorem two_matching {M : A α} (H : Hits M) : Matching (two M) := by
  intro c d x
  obtain ⟨y,z⟩ := H c d x
  refine ⟨y,false,fun p q t => ?_⟩
  by_cases e : p = q
  · subst q; simpa [two,change] using z t
  · simp [two,change,e,Ne.symm e,On]

theorem Plain.two {F : Fin h → A α} (P : Plain F) : Regular (fun i => Poly.two (F i)) := by
  constructor
  · unfold Poly.two
    have c := Normal.copy (β:=Bool) (F:=F) (n:=2*h) P.1
    refine Normal.change (β:=Coord α) c (fun (c,p,x) => (p,c,x)) ?_
    rintro ⟨p,c,x⟩
    exact ⟨(c,p,x),fun ⟨a,b,y⟩ => by simp;grind⟩
  · intro i
    rw [two_tr]
    exact ⟨two_matching (P.2 i).1,two_matching (P.2 i).2⟩

theorem length_one : Plain (fun _ : Fin 1 => had ⊗ (1 : Mat α)) := by
  have ht : hadᵀ = had := by apply Mat.ext; decide +kernel
  have hs : had * had = 2 •ₘ 1 := by apply Mat.ext; decide +kernel
  have s (f : Fin 1 → A α) : total f = f ⟨0,by decide⟩ := by
    apply total_at_one; intro j ne; omega
  constructor
  · intro φ
    rw [cross,s,s,tr_tensor,ht,tr_one,tensor_mul,hs,one_mul,← scalar_tensor,
      tensor_one,scale_twice,Int.sub_self]
    simp [Int.mul_comm]
  · intro i
    rw [tr_tensor,tr_one,ht]
    suffices H : Hits (had ⊗ (1 : Mat α)) from ⟨H,H⟩
    exact fun c d x => ⟨x,fun z =>
      ((on_one x z).scale (w_sign c d)).change (by simp [eq_comm])⟩

end Skew.Poly

namespace Skew
open Poly Index
open scoped Classical
variable {b h d a : Nat}
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

/-- Add the row support from the two-colour definition in the paper. -/
def Packet.Full (P : Packet b h) :=
  ∀ i c j, ∃ t : Bits b, ∀ u, On (u = t) (P.V i (c,u) j)

def Packet.matrix (P : Packet b h) (i : Fin h) : A (Bits b) :=
  ⟨fun x y => P.V x y i⟩

theorem Packet.Full.plain {P : Packet b h} (H : P.Full) : Plain P.matrix := by
  refine ⟨?_,fun i => ⟨fun c d x => H (c,x) d i,fun c d x => P.column (c,x) d i⟩⟩
  intro φ
  ext i j
  rw [cross_at]
  change sum elems (fun x : Bits (b+1) => correlation (P.V x i) (P.V x j) φ) = _
  rw [bit_sum,scale_at,one_at,Int.mul_comm (2 * _ * _),ite_mul]
  refine Eq.trans (P.gram i j φ) ?_
  congr 1 <;> apply Subsingleton.elim

theorem packet_of_plain {F : Fin h → A (Bits b)} (H : Plain F) :
    ∃ P : Packet b h, P.Full ∧ P.matrix = F := by
  let V := fun x y i => F i x y
  have gram (i j : Bool × Bits b) (φ : Int → Int) :
      isum (b+1) (fun u => correlation (V u i) (V u j) φ) =
      if i = j then 2*(h:Int)*φ 0 else 0 := by
    have e := congrArg (fun U : A (Bits b) => U i j) (H.1 φ)
    rw [cross_at,scale_at,one_at] at e
    rw [← bit_sum]
    change sum elems (fun u : Bool × Bits b => correlation (fun t => F t u i)
      (fun t => F t u j) φ) = _
    rw [e,Int.mul_comm (2 * _ * _),ite_mul]
  refine ⟨⟨V,fun ⟨c,x⟩ d i => (H.2 i).2 c d x,?_⟩,
    fun ⟨c,x⟩ d i => (H.2 i).1 c d x,rfl⟩
  intro i j φ
  refine Eq.trans (gram i j φ) ?_
  congr 1 <;> apply Subsingleton.elim

theorem Packet.Paired.full {P : Packet (b+1) h} (H : P.Paired) : P.Full := by
  rintro ⟨c,x⟩ d i
  exact (H i).1.hits c d x

theorem Packet.Full.copies {P : Packet b h} (H : P.Full) :
    ∃ Q : Packet (b+1) h, Q.Paired := by
  obtain ⟨Q,hQ,_⟩ := packet_of_regular (b:=b) H.plain.two
  exact ⟨Q,hQ⟩

theorem Packet.Full.widen {P : Packet b h} (H : P.Full) (e : b ≤ d) :
    ∃ Q : Packet d h, Q.Full := by
  induction e with
  | refl => exact ⟨P,H⟩
  | step _ ih =>
    obtain ⟨_,u⟩ := ih
    obtain ⟨Q,v⟩ := u.copies
    exact ⟨Q,v.full⟩

theorem Packet.Paired.widen {P : Packet (b+1) h} (H : P.Paired) (e : b ≤ d) :
    ∃ Q : Packet (d+1) h, Q.Paired := by
  rcases Nat.eq_or_lt_of_le e with eq|lt
  · subst d; exact ⟨P,H⟩
  obtain ⟨_,u⟩ := H.full.widen (d:=d) lt
  exact u.copies

theorem packet_seed (b : Nat) : ∃ P : Packet b 1, P.Full := by
  obtain ⟨P,p,_⟩ := packet_of_plain (b:=b) (length_one (α:=Bits b))
  exact ⟨P,p⟩

theorem packet_product {P : Packet b a} {Q : Packet d h} (p : P.Full) (q : Q.Full) :
    ∃ R : Packet (max b d) (2*a*h), R.Full := by
  obtain ⟨_,r⟩ := p.widen (Nat.le_max_left b d)
  obtain ⟨_,s⟩ := q.widen (Nat.le_max_right b d)
  obtain ⟨F,z⟩ := r.plain.product s.plain
  obtain ⟨R,t,_⟩ := packet_of_plain (b:=max b d) z
  exact ⟨R,t⟩

theorem paired_max {P : Packet (b+1) a} {Q : Packet (d+1) h}
    (p : P.Paired) (q : Q.Paired) :
    ∃ R : Packet (max b d+1) (2*a*h), R.Paired := by
  obtain ⟨U,r⟩ := p.widen (Nat.le_max_left b d)
  obtain ⟨V,s⟩ := q.widen (Nat.le_max_right b d)
  exact paired_product U V r s

#print axioms packet_seed
#print axioms packet_product
#print axioms paired_max
end Skew
