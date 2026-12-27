import FJ.Combinatorics.MaximalDeterminants.SplitLift

/-! Exact iteration with an unchanged border. The existential package
records the order, border size, number of summands and normalized value. -/

namespace FJ.MaxDet

inductive Seed : Nat → Nat → Nat → Rat → Prop where
  | mk {α β : Type} [DecidableEq α] [DecidableEq β]
      {I : List α} {D : List β} {W C : Matrix α α} {X Y : Matrix α β}
      {r : Nat} {c : Rat} (di : I.Nodup) (dd : D.Nodup) (p : 0 < I.length)
      (w : Signs W I I) (x : Signs X I D) (y : Signs Y I D)
      (g : BorderGram I D W X Y I.length C)
      (s : HSum I I W r) (e : weighted (fun _ => (I.length : Rat)⁻¹) C I = c) :
      Seed I.length D.length r c

def Realized (n : Nat) (z : Rat) := ∃ A : Square n, SignSquare A ∧ detSq A = z

theorem Signs.realize {α : Type} {A : Matrix α α} {I : List α} (g : Signs A I I) :
    Realized I.length (det A I * det A I) := by
  let B : Square I.length := fun i j => A (I.get i) (I.get j)
  have f : SignSquare B := fun i _ j _ => g _ (I.get_mem i) _ (I.get_mem j)
  have t := det_map A I.get (List.finRange I.length)
  rw [enumerate] at t
  exact ⟨B,f,by rw [t]; rfl⟩

theorem Realized.lower {n : Nat} {z : Rat} (h : Realized n z) : z ≤ D2 n := by
  obtain ⟨A,s,rfl⟩ := h
  exact le_D2 s

theorem BorderGram.replace {α β : Type} [DecidableEq α] [DecidableEq β]
    {I : List α} {D : List β} {W V C : Matrix α α} {X Y : Matrix α β} {a : Rat}
    (h : BorderGram I D W X Y a C) (e : ∀ i ∈ I, ∀ j ∈ I, V i j = W i j) :
    BorderGram I D V X Y a C := by
  refine ⟨h.frame,?_,?_⟩
  · intro i hi b hb
    refine Eq.trans ?_ (h.kernel i hi b hb)
    exact total_congr fun j hj => congrArg (· * Y j b) (e i hi j hj)
  · intro i hi j hj
    refine Eq.trans ?_ (h.core i hi j hj)
    apply congrArg (· + gram D X i j)
    apply total_congr
    intro k hk; unfold transpose; rw [e i hi k hk,e j hj k hk]

namespace Seed

variable {m d r t : Nat} {c : Rat}

theorem realize (h : Seed m d r c) : Realized (d+m) ((m : Rat)^(d+m)*c) := by
  cases h with
  | @mk α β _ _ I D W C X Y r c di dd p w x y g s e =>
    let B : Matrix β β := fun _ _ => 1
    have q := Rat.natCast_pos.mpr p
    have a := (join_signs (I := D) (K := D) (A := B) (fun _ _ _ _ => .inl rfl)
        y.transposed x w).realize
    rw [g.filled (Rat.ne_of_gt q) di dd B,g.det_sq q di dd,e,length_tagged] at a
    exact a

theorem pad (h : Seed m d r c) (p : 0 < r) (l : r ≤ t) (u : t%2 = r%2) :
    Seed m d t c := by
  cases h with
  | @mk _ _ _ _ _ _ _ _ _ _ _ _ di dd n w x y g s e =>
    have sum := s
    obtain ⟨L,hl,a,_⟩ := s
    obtain ⟨H,z⟩ := List.exists_mem_of_ne_nil L (by intro b; simp [b] at hl; omega)
    rw [show t = r+2*((t-r)/2) by omega]
    exact .mk di dd n w x y g (sum.pad (a H z) _) e

theorem lift {γ ι : Type} [DecidableEq γ] [DecidableEq ι]
    {P : List γ} {K : List ι} {b : Rat} {L : ι → Matrix γ γ}
    (h : Seed m d r c) (plane : AffinePlane P K L b) (dp : P.Nodup) (p : 0 < P.length)
    (len : K.length = r) (o : r%2 = 1) :
    Seed (P.length*m) d r c := by
  cases h with
  | @mk α β _ _ I D W C X Y _ _ di dd n w x y g s e =>
    obtain ⟨A,f,u⟩ := s.index plane.indices len
    have v : Signs (msum K A) I I := by
      intro i hi j hj; rw [u i hi j hj]; exact w i hi j hj
    have pass := plane.borderGram (fun i hi => (f i hi).2) (g.replace u)
    have l := plane.retain_sum (by omega) f
    rw [len] at l
    have z := (weighted_blowup di dp (Rat.natCast_pos.mpr p) (Rat.natCast_pos.mpr n) C).trans e
    rw [← length_pairs]
    refine .mk (C := blowup γ C) (pairs_nodup dp di) dd (by rw [length_pairs]; exact Nat.mul_pos p n)
      (plane.lift_signs (fun i hi => (f i hi).1) v) (copies_sign P x) (copies_sign P y) ?_ l ?_
    · rw [length_pairs,Rat.natCast_mul]; exact pass
    · rw [length_pairs,Rat.natCast_mul]; exact z

end Seed
end FJ.MaxDet
