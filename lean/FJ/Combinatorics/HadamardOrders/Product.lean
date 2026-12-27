import FJ.Combinatorics.HadamardOrders.Paired

/-! The product operation on paired packets at a common width. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {a b : Nat} [Index α] [DecidableEq α]

def stamp (i : Fin a) (c : Bool) (j : Fin b) : Fin (2*a*b) :=
  ⟨j.val + (2*i.val+c.toNat)*b, by
    have d : 2*i.val+c.toNat+1 ≤ 2*a := by cases c <;> simp <;> omega
    have e := Nat.mul_le_mul_right b d
    rw [Nat.add_mul, Nat.one_mul] at e; omega⟩

def ticket : Fin b × Bool × Fin a → Fin (2*a*b)
  | (j,c,i) => stamp i c j

theorem ticket_unique (t : Fin (2*a*b)) :
    ∃ x, ∀ z, ticket (a:=a) (b:=b) z = t ↔ z = x := by
  have hb : 0 < b := by
    by_cases be : b = 0
    case neg => omega
    subst b; have z := t.isLt; omega
  let k := t.val / b
  have hk : k < 2*a := (Nat.div_lt_iff_lt_mul hb).mpr t.isLt
  have h (c : Bool) : 2*(k/2)+c.toNat = k ↔ c = decide (k%2 = 1) := by
    cases c <;> simp <;> omega
  refine ⟨(⟨t.val%b,Nat.mod_lt _ hb⟩,decide (k%2 = 1),⟨k/2, by omega⟩),
    fun ⟨j,c,i⟩ => ⟨fun d => ?_,fun d => ?_⟩⟩
  · have s : j.val + (2*i.val+c.toNat)*b = t.val := congrArg Fin.val d
    have m := congrArg (· % b) s
    have q := congrArg (· / b) s
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt] at m
    simp only [Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt j.isLt,Nat.zero_add] at q
    change 2*i.val+c.toNat = k at q
    have z : i.val = k/2 := by cases c <;> simp at q <;> omega
    rw [z] at q
    exact Prod.ext (Fin.ext m) (Prod.ext ((h _).mp q) (Fin.ext z))
  · rw [d]
    apply Fin.ext
    simp only [ticket,stamp,(h _).mpr rfl,Nat.mul_comm k b]
    exact Nat.mod_add_div _ _

def proj (c : Bool) : A α :=
  ⟨fun i j => if i = j ∧ i.1 = c then 1 else 0⟩

theorem proj_tr (c : Bool) : (proj (α:=α) c)ᵀ = proj c := by
  ext i j; simp only [tr_at,proj];split <;> split <;> grind

theorem proj_act (c : Bool) (X : A α) (i j : Bool × α) :
    (proj (α:=α) c * X) i j = if i.1 = c then X i j else 0 := by
  rw [mul_at,sum_single elems nodup i (mem i)]
  · simp [proj];split <;> simp
  · intro k ne; simp [proj,Ne.symm ne]

theorem proj_mul (u v : Bool) :
    proj (α:=α) u * proj (α:=α) v = if u = v then proj u else 0 := by
  ext i j
  rw [proj_act]
  split <;> split <;> simp only [proj,zero_at] <;> split <;> grind

theorem proj_sum : proj (α:=α) false + proj true = 1 := by
  ext ⟨i,x⟩ j; cases i <;> simp [proj]

def bridge (F G : A α) (u : Bool) := F * (proj (α:=α) u * G)

theorem bridge_tr (F G : A α) (u : Bool) :
    (bridge F G u)ᵀ = bridge Gᵀ Fᵀ u := by
  simp only [bridge,tr_mul,proj_tr,assoc]

theorem bridge_at (F G : A α) (u : Bool) (i j : Bool × α) :
    bridge F G u i j = sum elems (fun x => F i (u,x) * G (u,x) j) := by
  rw [bridge,mul_at]
  change sum (pairs [false,true] elems) _ = _
  rw [sum_pairs,sum_single [false,true] (by decide) u (by cases u <;> decide)]
  · simp only [proj_act,if_true]
  · intro d ne; apply sum_vanish; intro t; simp [proj_act,ne]

theorem bridge_match (F G : Coeff α) (f : Matching F) (g : Matching G) (u : Bool) :
    Matching (bridge F G u) := by
  intro c d x
  obtain ⟨y,a,hy⟩ := f c u x
  obtain ⟨z,b,hz⟩ := g u d y
  refine ⟨z,a ^^ b,fun p q t => ?_⟩
  rw [bridge_at,sum_single elems nodup (p ^^ a,y) (mem _)]
  · have s := (hy p _ _).1 ⟨rfl,rfl⟩
    exact ((hz (p ^^ a) q t).scale s).change (by simp)
  · rintro ⟨r,w⟩ ne
    rw [(hy p r w).2 (fun e => ne (Prod.ext e.1 e.2)),Int.zero_mul]

def Product (F : Fin a → A α) (G : Fin b → A α) (Z : Fin (2*a*b) → A α) : Prop :=
  ∀ i c j, Z (stamp i c j) = bridge (F i) (G j) c

theorem product_exists (F : Fin a → A α) (G : Fin b → A α) : ∃ Z, Product F G Z := by
  let f (z : Fin b × Bool × Fin a) := bridge (F z.2.2) (G z.1) z.2.1
  let inv (y : Fin (2*a*b)) := Classical.choose (ticket_unique y)
  have e (x : Fin b × Bool × Fin a) : inv (ticket x) = x :=
    ((Classical.choose_spec (ticket_unique (ticket x)) x).mp rfl).symm
  refine ⟨fun y => f (inv y), fun i c j => ?_⟩
  change f (inv (ticket (j,c,i))) = _
  rw [e]

theorem Product.split (f : Fin (2*a*b) → Mat α) :
    total f = total fun j => total fun c => total fun i => f (stamp i c j) := by
  rw [← total_reindex ticket ticket_unique f,total_pair]
  exact total_congr fun _ => total_pair _

theorem right_cross (F : Fin a → Mat α) (U V : Mat α) (φ : Int → Int) :
    cross (fun i => F i * U) (fun i => F i * V) φ =
      Uᵀ * cross F F φ * V := by
  simp only [cross,tr_mul,← total_mul,← mul_total,mul_scale,scale_mul,assoc]

def adjust (j k : Fin b) (c d : Bool) (φ : Int → Int) (x : Int) :=
  φ ((2*x + d.toNat-c.toNat)*b + k.val - j.val)

theorem product_inner {F : Fin a → A α} {G : Fin b → A α} {Z : Fin (2*a*b) → A α}
    (P : Product F G Z) (H : Normal F (2*a)) (j k : Fin b) (c d : Bool)
    (φ : Int → Int) :
    (total fun i => total fun r =>
      φ (((stamp r d k).val:Int)-(stamp i c j).val) •ₘ
        ((Z (stamp i c j))ᵀ * Z (stamp r d k))) =
    (2*(a:Int)*adjust j k c d φ 0) •ₘ
      ((G j)ᵀ * ((proj (α:=α) c * proj d) * G k)) := by
  have e (i r : Fin a) :
      φ (((stamp r d k).val:Int)-(stamp i c j).val) =
        adjust j k c d φ ((r.val:Int)-i.val) := by
    unfold adjust; apply congrArg; simp only [stamp,Int.natCast_add,Int.natCast_mul];grind
  unfold Product at P
  simp only [P,e,bridge]
  change cross (fun i => F i * (proj c * G j)) (fun r => F r * (proj d * G k))
    (adjust j k c d φ) = _
  rw [right_cross,H,mul_scale,scale_mul,mul_one,tr_mul,proj_tr,assoc,assoc]

private theorem shuffle (f : Bool → Fin a → Fin b → Bool → Mat α) :
    (total fun c => total fun i => total fun k => total (f c i k)) =
    total fun k => total fun c => total fun d => total fun i => f c i k d := by
  rw [total_swap (fun k c => total fun d => total fun i => f c i k d)]
  apply total_congr; intro c
  rw [total_swap (fun i k => total (f c i k))]
  exact total_congr fun k => total_swap (fun i d => f c i k d)

theorem product_pair {F : Fin a → A α} {G : Fin b → A α} {Z : Fin (2*a*b) → A α}
    (P : Product F G Z) (H : Normal F (2*a)) (j k : Fin b) (φ : Int → Int) :
    (total fun c => total fun i => total fun d => total fun r =>
      φ (((stamp r d k).val:Int)-(stamp i c j).val) •ₘ
        ((Z (stamp i c j))ᵀ * Z (stamp r d k))) =
    (2*(a:Int)) •ₘ (φ ((k.val:Int)-j.val) •ₘ ((G j)ᵀ * G k)) := by
  have move (c : Bool) :
      (total fun i => total fun d => total fun r =>
        φ (((stamp r d k).val:Int)-(stamp i c j).val) •ₘ
          ((Z (stamp i c j))ᵀ * Z (stamp r d k))) =
      total fun d => (2*(a:Int)*adjust j k c d φ 0) •ₘ
        ((G j)ᵀ * ((proj (α:=α) c * proj d) * G k)) := by
    rw [total_swap (fun i d => total fun r =>
        φ (((stamp r d k).val:Int)-(stamp i c j).val) •ₘ
          ((Z (stamp i c j))ᵀ * Z (stamp r d k)))]
    exact total_congr fun d => product_inner P H j k c d φ
  have z (c : Bool) : adjust j k c c φ 0 = φ ((k.val:Int)-j.val) := by
    unfold adjust; apply congrArg; simp
  simp only [move]
  simp only [total_bool,z,proj_mul,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,zero_mul,mul_zero,scale_zero,zero_add,add_zero]
  rw [← scale_add,← mul_add,← add_mul,proj_sum,one_mul,scale_twice]

theorem Product.normal {F : Fin a → A α} {G : Fin b → A α} {Z : Fin (2*a*b) → A α}
    (P : Product F G Z) (H : Normal F (2*a)) (L : Normal G (2*b)) :
    Normal Z (2*((2*a*b:Nat):Int)) := by
  intro φ
  let T (j : Fin b) (c : Bool) (i : Fin a) (k : Fin b) (d : Bool) :=
    total fun r => φ (((stamp r d k).val:Int)-(stamp i c j).val) •ₘ
      ((Z (stamp i c j))ᵀ * Z (stamp r d k))
  have step (j : Fin b) :
      (total fun c => total fun i => total fun k => total (T j c i k)) =
      total fun k => (2*(a:Int)) •ₘ (φ ((k.val:Int)-j.val) •ₘ ((G j)ᵀ * G k)) := by
    rw [shuffle (T j)]
    apply total_congr;intro k
    rw [← total_congr (fun c => total_swap (fun i d => T j c i k d))]
    exact product_pair P H j k φ
  unfold cross
  rw [Product.split]
  simp only [Product.split (a:=a) (b:=b) (α:=Bool × α)]
  change (total fun j => total fun c => total fun i => total fun k => total (T j c i k)) = _
  simp only [step,total_scale]
  change (2*(a:Int)) •ₘ cross G G φ = _
  rw [L,scale_twice]
  congr 1
  simp only [Int.natCast_mul];grind

theorem Regular.product {F : Fin a → Coeff α} {G : Fin b → Coeff α}
    (H : Regular F) (L : Regular G) :
    ∃ Z : Fin (2*a*b) → Coeff α, Regular Z := by
  obtain ⟨Z,P⟩ := product_exists F G
  refine ⟨Z,P.normal H.1 L.1,fun t => ?_⟩
  obtain ⟨⟨j,c,i⟩,ht⟩ := ticket_unique t
  have e : stamp i c j = t := (ht _).mpr rfl
  rw [← e,P i c j,bridge_tr]
  exact ⟨bridge_match _ _ (H.2 i).1 (L.2 j).1 c,bridge_match _ _ (L.2 j).2 (H.2 i).2 c⟩

end Skew.Poly

namespace Skew
open Poly
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

/-- The product part of Lemma 2.2 at a common log-width b+2. -/
theorem paired_product {a b d : Nat} (P : Packet (d+1) a) (Q : Packet (d+1) b)
    (p : P.Paired) (q : Q.Paired) :
    ∃ R : Packet (d+1) (2*a*b), R.Paired := by
  obtain ⟨F,H⟩ := p.regular.product q.regular
  obtain ⟨R,r,_⟩ := packet_of_regular (b:=d) (F:=F) H
  exact ⟨R,r⟩

#print axioms paired_product
end Skew
