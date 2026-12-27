import FJ.Combinatorics.HadamardOrders.TriProduct

/-! Insertion keeps one common bit order. Inside a colour, place the
outside block and the first tensor colour before the two old bit lists. -/
namespace Skew.Poly
open Tree
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
variable {n m a b : Nat}

theorem Ordered.arm {M : A (Bits n)} (P : Ordered n M) (u : Bool) :
    Ordered n (Poly.arm (α:=Bits n) u * M) := by
  intro c d
  simp only [arm_at]
  exact (P u d).signs (g:=fun _ _ => w c u) (fun _ _ => w_sign c u)

theorem Ordered.neg {M : A (Bits n)} (P : Ordered n M) : Ordered n (-M) :=
  fun c d => (P c d).neg

def layout (n m : Nat) : Bool × Bits (m+n+2) → Bool × T (Bits n) (Bits m)
  | (c,t,u,p) =>
    let z := parts (m:=m) n p
    (t,(u,z.1),c ^^ u,z.2)

theorem layout_unique (n m : Nat) (w : Bool × T (Bits n) (Bits m)) :
    ∃ x, ∀ t, layout n m t = w ↔ t = x := by
  rcases w with ⟨t,⟨u,x⟩,v,y⟩
  obtain ⟨p,hp⟩ := parts_unique n (x,y)
  refine ⟨(v ^^ u,t,u,p),fun ⟨a,r,s,z⟩ => ?_⟩
  have e := hp z
  rw [Prod.ext_iff] at e
  change layout n m (a,r,s,z) = _ ↔
    (a,r,s,z) = ((v ^^ u,t,u,p) : Bool × Bool × Bool × Bits (m+n))
  have g : (a ^^ u) = v ↔ a = (v ^^ u) := by
    cases a <;> cases u <;> cases v <;> decide
  simp only [layout,Prod.mk.injEq]
  grind

theorem wing {M : A (Bits n)} (P : Ordered n M) (c d : Bool) (m : Nat) :
    Tri (m+n+1) (fun (u,x) (v,y) =>
      (M ⊗ (1 : A (Bits m))) ((u,(parts n x).1),c ^^ u,(parts n x).2)
        ((v,(parts n y).1),d ^^ v,(parts n y).2)) := by
  apply Tri.branch _ (c ^^ d)
  · intro u
    have r : (d ^^ (u ^^ (c ^^ d))) = (c ^^ u) := by
      cases c <;> cases d <;> cases u <;> decide
    simp only [tensor_at,one_at,Prod.mk.injEq,r,true_and]
    simpa only [one_at] using (P u (u ^^ (c ^^ d))).bundle (Tri.unit m)
  · intro u v x y e
    have r : (c ^^ u) ≠ (d ^^ v) := by
      cases c <;> cases d <;> cases u <;> cases v <;> first | decide | exact (e rfl).elim
    simp [r]

theorem middle_slice {M : A (Bits m)} (P : Ordered m M) (c d : Bool) (n : Nat) :
    Tri (m+n+1) (fun (u,x) (v,y) =>
      ((1 : A (Bits n)) ⊗ M) ((u,(parts n x).1),c ^^ u,(parts n x).2)
        ((v,(parts n y).1),d ^^ v,(parts n y).2)) := by
  apply Tri.branch _ false
  · intro u
    simpa only [tensor_at,one_at,Prod.mk.injEq,Bool.xor_false,true_and] using
      (Tri.unit n).bundle (P (c ^^ u) (d ^^ u))
  · intro u v x y e
    simp at e
    simp [e]

theorem ordered_flank {M N : A (Bits n)} (P : Ordered n M) (Q : Ordered n N)
    (m : Nat) : Ordered (m+n+2) (change (layout n m)
    (quad (M ⊗ (1 : A (Bits m))) 0 0 (N ⊗ (1 : A (Bits m))))) := by
  intro c d
  apply Tri.branch _ false
  · intro t
    cases t
    · exact wing P c d m
    · exact wing Q c d m
  · intro i j x y e
    cases i <;> cases j <;> first | exact (e rfl).elim | rfl

theorem ordered_core {M N : A (Bits m)} (P : Ordered m M) (Q : Ordered m N)
    (n : Nat) : Ordered (m+n+2) (change (layout n m)
    (quad 0 ((1 : A (Bits n)) ⊗ M) ((1 : A (Bits n)) ⊗ N) 0)) := by
  intro c d
  apply Tri.branch _ true
  · intro t
    cases t
    · exact middle_slice P c d n
    · exact middle_slice Q c d n
  · intro i j x y e
    cases i <;> cases j <;> first | exact (e rfl).elim | rfl

end Skew.Poly

namespace Skew
open Poly
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

theorem Labelled.insert {n m a b : Nat} (P : Labelled n a) (Q : Labelled m b) :
    Labelled (m+n+2) (2*a+b) := by
  obtain ⟨F,L,f⟩ := P
  obtain ⟨G,H,g⟩ := Q
  obtain ⟨U,hu,hz⟩ := on_intervals (fun c i => arm (α:=Bits n) c * F i) (fun _ : Fin b => 0)
  obtain ⟨V,vz,hv⟩ := on_intervals (fun _ (_ : Fin a) => 0) G
  have E : Outer F U := ⟨hu,hz⟩
  have D : Inner G V := ⟨hv,vz⟩
  refine ⟨fun i => change (layout n m) (matrix U V i),
    (matrix_normal (E.normal L) (D.normal H)).change (layout n m) (layout_unique n m),?_⟩
  have z : -(0 : Mat (T (Bits n) (Bits m))) = 0 := by ext; simp
  intro i
  rcases cover i with ⟨j,c,rfl⟩|⟨j,rfl⟩
  · simp only [matrix,complete,reflect,rev_flank,hu,vz,tensor_zero,tr_zero,z,
      tr_tensor,tr_one]
    exact ordered_flank ((f j).arm c) ((f (rev j)).arm (!c)).transpose m
  · simp only [matrix,complete,reflect,rev_core,hv,hz,zero_tensor,tr_zero,
      tr_tensor,tr_one,← tensor_neg]
    exact ordered_core (g j) (g (rev j)).transpose.neg n

end Skew
