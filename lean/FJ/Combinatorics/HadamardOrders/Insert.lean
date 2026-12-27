import FJ.Combinatorics.HadamardOrders.Intervals

/-! The two commuting tensor factors for insertion and their supports. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {a b h : Nat} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def reflect (F : Fin h → Mat α) (i : Fin h) := (F (rev i))ᵀ

theorem Normal.reflect {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    Normal (Poly.reflect F) n := by
  intro φ
  have E := H.transpose (fun x => φ (-x))
  rw [Int.neg_zero] at E
  refine Eq.trans ?_ E
  unfold cross
  rw [← sum_flip rev rev_rev (fun i => total fun j =>
    φ ((j.val:Int)-i.val) •ₘ ((Poly.reflect F i)ᵀ * Poly.reflect F j))]
  apply total_congr; intro i
  rw [← sum_flip rev rev_rev (fun j =>
    φ ((j.val:Int)-(rev i).val) •ₘ ((Poly.reflect F (rev i))ᵀ * Poly.reflect F j))]
  apply total_congr; intro j
  have e : ((rev j).val:Int)-(rev i).val = -((j.val:Int)-i.val) := by
    simp only [rev];omega
  rw [e];simp only [Poly.reflect,rev_rev]

theorem Normal.negate {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    Normal (fun i => -F i) n := by
  intro φ
  simp only [cross,tr_neg,neg_mul,mul_neg,neg_neg]
  exact H _

theorem total_tensor_left (f : Fin h → Mat α) (Y : Mat β) :
    total (fun i => f i ⊗ Y) = total f ⊗ Y := by
  ext i j;simp only [total_at,tensor_at,sum_scale_right]

theorem Normal.extend {F : Fin h → Mat α} {n : Int} (H : Normal F n) :
    Normal (fun i => F i ⊗ (1 : Mat β)) n := by
  intro φ
  simp only [cross,tr_tensor,tr_one,tensor_mul,one_mul,scalar_tensor,total_tensor_left]
  change cross F F φ ⊗ (1 : Mat β) = _
  rw [H,← scalar_tensor,tensor_one]

def complete (F G : Fin h → Mat α) (i : Fin h) :=
  quad (F i) (G i) (-reflect G i) (reflect F i)

theorem complete_cancel (F G : Fin h → Mat α) (C : ∀ i j, Comm (F i)ᵀ (G j))
    (φ : Int → Int) :
    cross F G φ + cross (fun i => -reflect G i) (reflect F) φ = 0 := by
  have e : cross (fun i => -reflect G i) (reflect F) φ =
      total fun i => total fun j => φ ((j.val:Int)-i.val) •ₘ (-((F i)ᵀ * G j)) := by
    unfold cross
    rw [← sum_flip rev rev_rev (fun i => total fun j =>
          φ ((j.val:Int)-i.val) •ₘ ((-reflect G i)ᵀ * reflect F j)),
        total_swap (fun i j => φ ((j.val:Int)-i.val) •ₘ (-((F i)ᵀ * G j)))]
    apply total_congr; intro i
    rw [← sum_flip rev rev_rev (fun j =>
      φ ((j.val:Int)-(rev i).val) •ₘ ((-reflect G (rev i))ᵀ * reflect F j))]
    apply total_congr; intro j
    have d : ((rev j).val:Int)-(rev i).val = (i.val:Int)-j.val := by
      simp only [rev];omega
    simp only [d,reflect,rev_rev,tr_neg,tr_tr,neg_mul]
    rw [show G i * (F j)ᵀ = (F j)ᵀ * G i from (C j i).swap]
  have z (n : Int) (X : Mat α) : n •ₘ X + n •ₘ (-X) = 0 := by
    ext; simp [Int.mul_neg];omega
  rw [e]
  simp only [cross,← total_add,z,total_zero]

theorem complete_normal {F G : Fin h → Mat α} {m n : Int}
    (H : Normal F m) (L : Normal G n) (C : ∀ i j, Comm (F i)ᵀ (G j)) :
    Normal (complete F G) (m+n) := by
  intro φ
  have e := congrArg tr (complete_cancel F G C (fun d => φ (-d)))
  rw [tr_add,cross_swap,cross_swap,tr_zero] at e
  unfold complete
  rw [quad_cross,complete_cancel F G C,e,H,L,L.reflect.negate,H.reflect,
    quad_one,Int.add_mul]

abbrev T (α β : Type) := (Bool × α) × (Bool × β)
abbrev Mix (α β : Type) := Bool × α × Bool × β

def matrix (U : Fin h → A α) (V : Fin h → A β) :=
  complete (fun i => U i ⊗ (1 : A β)) (fun i => (1 : A α) ⊗ V i)

theorem matrix_normal {U : Fin (2*a+b) → A α} {V : Fin (2*a+b) → A β}
    (A : Normal U (2*(2*a))) (B : Normal V (2*b)) :
    Normal (matrix U V) (2*((2*a+b:Nat):Int)) := by
  rw [show 2*((2*a+b:Nat):Int) = 2*(2*(a:Int))+2*b by omega]
  exact complete_normal A.extend B.copy (fun i j => by
    simp [Comm,tensor_mul])

def indices : Bool × Mix α β → Bool × T α β
  | (c,t,x,d,y) => (t,(c ^^ d,x),d,y)

theorem index_unique (y : Bool × T α β) : ∃ x, ∀ t, indices t = y ↔ t = x := by
  rcases y with ⟨t,⟨c,x⟩,d,y⟩
  refine ⟨(c ^^ d,t,x,d,y),fun ⟨u,i,w,v,z⟩ => ?_⟩
  simp only [indices,Prod.mk.injEq]
  cases u <;> cases v <;> cases c <;> cases d <;> simp <;> grind

theorem arm_hits {M : A α} (P : Hits M) (u : Bool) : Hits (arm (α:=α) u * M) := by
  intro c d x
  obtain ⟨y,e⟩ := P u d x
  refine ⟨y,fun z => ?_⟩
  rw [arm_at]; exact (e z).scale (w_sign c u)

theorem arm_hits_tr {M : A α} (P : Hits Mᵀ) (u : Bool) : Hits (arm (α:=α) u * M)ᵀ := by
  intro c d x
  obtain ⟨y,e⟩ := P c u x
  refine ⟨y,fun z => ?_⟩
  rw [tr_at,arm_at]; exact (e z).scale (w_sign d u)

theorem Hits.neg {M : A α} (H : Hits M) : Hits (-M) := by
  intro c d x
  obtain ⟨y,e⟩ := H c d x
  exact ⟨y,fun z => (e z).neg⟩

theorem flank_hits {M N : A α} (P : Hits M) (Q : Hits N) :
    Hits (change indices (quad (M ⊗ (1 : A β)) 0 0 (N ⊗ (1 : A β)))) := by
  rintro c d ⟨t,x,u,y⟩
  have slice (X : A α) (H : Hits X) :
      ∃ w, ∀ z v k,
      On (v = u ∧ z = w ∧ k = y)
        ((X ⊗ (1 : A β)) ((c ^^ u,x),u,y) ((d ^^ v,z),v,k)) := by
    obtain ⟨w,e⟩ := H (c ^^ u) (d ^^ u) x
    refine ⟨w,fun z v k => ?_⟩
    by_cases h : v = u
    · subst v
      exact ((e z).mul (on_one (u,y) (u,k))).change (by simp [eq_comm (a:=k)])
    · simp [On,h,Ne.symm h]
  cases t
  · obtain ⟨w,h⟩ := slice M P
    refine ⟨(false,w,u,y),fun ⟨s,z,v,k⟩ => ?_⟩
    cases s
    · exact (h z v k).change (by simp;grind)
    · simp [indices,change,quad,On]
  · obtain ⟨w,h⟩ := slice N Q
    refine ⟨(true,w,u,y),fun ⟨s,z,v,k⟩ => ?_⟩
    cases s
    · simp [indices,change,quad,On]
    · exact (h z v k).change (by simp;grind)

theorem core_hits {M N : A β} (P : Hits M) (Q : Hits N) :
    Hits (change indices (quad 0 ((1 : A α) ⊗ M) ((1 : A α) ⊗ N) 0)) := by
  rintro c d ⟨t,x,u,y⟩
  let v := d ^^ c ^^ u
  have eq (s : Bool) : (c ^^ u) = (d ^^ s) ↔ s = v := by
    unfold v; cases c <;> cases d <;> cases u <;> cases s <;> decide
  have slice (X : A β) (H : Hits X) :
      ∃ w, ∀ z s k,
      On (z = x ∧ s = v ∧ k = w)
        (((1 : A α) ⊗ X) ((c ^^ u,x),u,y) ((d ^^ s,z),s,k)) := by
    obtain ⟨w,e⟩ := H u v y
    refine ⟨w,fun z s k => ?_⟩
    by_cases h : s = v
    · subst s
      exact ((on_one (c ^^ u,x) (d ^^ v,z)).mul (e k)).change
        (by simp [eq,eq_comm (a:=z)])
    · simp [On,eq,h]
  cases t
  · obtain ⟨w,h⟩ := slice M P
    refine ⟨(true,x,v,w),fun ⟨s,z,r,k⟩ => ?_⟩
    cases s
    · simp [indices,change,quad,On]
    · exact (h z r k).change (by simp)
  · obtain ⟨w,h⟩ := slice N Q
    refine ⟨(false,x,v,w),fun ⟨s,z,r,k⟩ => ?_⟩
    cases s
    · exact (h z r k).change (by simp)
    · simp [indices,change,quad,On]

theorem Plain.insert {F : Fin a → A α} {G : Fin b → A β} (P : Plain F) (Q : Plain G) :
    ∃ Z : Fin (2*a+b) → A (Mix α β), Plain Z := by
  obtain ⟨U,hu,hz⟩ := on_intervals (fun c i => arm (α:=α) c * F i) (fun _ : Fin b => 0)
  obtain ⟨V,vz,hv⟩ := on_intervals (fun _ (_ : Fin a) => 0) G
  have E : Outer F U := ⟨hu,hz⟩
  have L : Inner G V := ⟨hv,vz⟩
  refine ⟨fun i => change indices (matrix U V i),
    (matrix_normal (E.normal P.1) (L.normal Q.1)).change indices index_unique,?_⟩
  have t (M : Mat (Bool × T α β)) :
      (change indices M)ᵀ = change indices Mᵀ := rfl
  have z : -(0 : Mat (T α β)) = 0 := by ext; simp
  intro i
  rcases cover i with ⟨j,c,rfl⟩|⟨j,rfl⟩
  · simp only [matrix,complete,reflect,rev_flank,hu,vz,tensor_zero,tr_zero,z,
      tr_tensor,tr_one,t,quad_tr,tr_tr]
    exact ⟨flank_hits (arm_hits (P.2 j).1 c) (arm_hits_tr (P.2 (rev j)).2 (!c)),
      flank_hits (arm_hits_tr (P.2 j).2 c) (arm_hits (P.2 (rev j)).1 (!c))⟩
  · simp only [matrix,complete,reflect,rev_core,hv,hz,zero_tensor,tr_zero,
      tr_tensor,tr_one,t,quad_tr,tr_tr,tr_neg,← tensor_neg]
    exact ⟨core_hits (Q.2 j).1 (Q.2 (rev j)).2.neg,
      core_hits (Q.2 (rev j)).1.neg (Q.2 j).2⟩

theorem Plain.reindex {F : Fin h → A α} (P : Plain F) (e : size β = size α) :
    ∃ G : Fin h → A β, Plain G := by
  let ord (x : β) : Fin (size β) := Classical.choose (List.get_of_mem (mem x))
  have o (x : β) : label (ord x) = x := Classical.choose_spec (List.get_of_mem (mem x))
  have l (i : Fin (size β)) : ord (label i) = i := (label_inj _ _).mp (o _)
  let f (x : β) : α := label (Fin.cast e (ord x))
  have p (y : α) : ∃ x, ∀ t, f t = y ↔ t = x := by
    obtain ⟨i,rfl⟩ := (show ∃ i : Fin (size α), label i = y from List.get_of_mem (mem y))
    refine ⟨label (Fin.cast e.symm i),fun t => ?_⟩
    change label (Fin.cast e (ord t)) = label i ↔ _
    rw [label_inj]
    constructor
    · intro d
      have u : ord t = Fin.cast e.symm i := by
        exact congrArg (Fin.cast e.symm) d
      exact (o t).symm.trans (congrArg label u)
    · intro d; rw [d,l];rfl
  let r (i : Bool × β) := (i.1,f i.2)
  have hits (M : A α) (H : Hits M) : Hits (change r M) := by
    intro c d x
    obtain ⟨y,hy⟩ := H c d (f x)
    obtain ⟨z,hz⟩ := p y
    exact ⟨z,fun w => (hy (f w)).change (hz w)⟩
  refine ⟨fun i => change r (F i),P.1.change r ?_,
    fun i => ⟨hits _ (P.2 i).1,hits _ (P.2 i).2⟩⟩
  rintro ⟨c,y⟩
  obtain ⟨x,hx⟩ := p y
  exact ⟨(c,x),fun ⟨d,t⟩ => by simp [r,hx]⟩

end Skew.Poly

namespace Skew
open Poly
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

/-- The extra bit for the two-by-two assembly is in addition to the two colours. -/
theorem packet_insert {a b d e : Nat} {P : Packet d a} {Q : Packet e b}
    (p : P.Full) (q : Q.Full) : ∃ R : Packet (d+e+2) (2*a+b), R.Full := by
  obtain ⟨Z,t⟩ := p.plain.insert q.plain
  have n : size (Bits (d+e+2)) = size (Mix (Bits d) (Bits e)) := by
    have B : size Bool = 2 := rfl
    simp only [Mix,size_prod,bit_count,B,Nat.pow_add];grind
  obtain ⟨F,u⟩ := t.reindex n
  obtain ⟨R,r,_⟩ := packet_of_plain (b:=d+e+2) (F:=F) u
  exact ⟨R,r⟩

#print axioms packet_insert
end Skew
