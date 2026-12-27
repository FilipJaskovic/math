import FJ.Combinatorics.MaximalDeterminants.PositivePairs

/-!
Extending a prescribed selection by disjoint positive quadruples,
and taking complements to cover the full range of sizes.
-/

namespace FJ.MaxDet

variable {α β γ : Type} {I K E : List α} {J : List β} {A : Matrix α β}
  {n t : Nat} {s : Rat}

def rest [DecidableEq α] (I E : List α) := I.filter (fun i => decide (i ∉ E))

@[simp] theorem mem_rest [DecidableEq α] {i : α} : i ∈ rest I E ↔ i ∈ I ∧ i ∉ E := by
  simp [rest]

theorem rest_perm [DecidableEq α] (d : I.Nodup) (e : E.Nodup) (b : E ⊆ I) :
    (E ++ rest I E).Perm I := by
  have g : (E ++ rest I E).Nodup := List.nodup_append.mpr ⟨e,d.filter _,by simp; grind⟩
  have u : E ++ rest I E ⊆ I := by
    intro i hi; rcases List.mem_append.mp hi with a|a
    · exact b a
    · exact (mem_rest.mp a).1
  have v : I ⊆ E ++ rest I E := by intro i hi; simp [hi]; grind
  exact perm_of_len g u (Nat.le_antisymm (subset_length u g) (subset_length v d))

theorem rest_length [DecidableEq α] (d : I.Nodup) (e : E.Nodup) (b : E ⊆ I) :
    E.length + (rest I E).length = I.length := by
  simpa only [List.length_append] using (rest_perm d e b).length_eq

theorem Cut.remaining [DecidableEq α] (h : Cut A I J E n s) (d : I.Nodup)
    (z : Sign s) (v : ∀ j ∈ J, prod I (fun i => A i j) = s) :
    Cut A I J (rest I E) (I.length-n) 1 := by
  obtain ⟨e,b,rfl,u⟩ := h
  have l := rest_length d e b
  refine ⟨d.filter _,fun _ hi => (mem_rest.mp hi).1,by omega,?_⟩
  intro j hj
  have q := v j hj
  rw [← prod_perm (rest_perm d e b),prod_append,u _ hj] at q
  unfold Sign at z; grind

theorem Cut.add (h : Cut A I J E n s) (g : Cut A I J K t 1) (f : ∀ i ∈ K, i ∉ E) :
    Cut A I J (E++K) (n+t) s := by
  obtain ⟨e,a,rfl,u⟩ := h
  obtain ⟨b,c,rfl,v⟩ := g
  refine ⟨List.nodup_append.mpr ⟨e,b,by grind⟩,?_,List.length_append,?_⟩
  · intro _ hi; exact (List.mem_append.mp hi).elim (@a _) (@c _)
  intro j hj; rw [prod_append,u _ hj,v _ hj,Rat.mul_one]

theorem Cut.complement [DecidableEq α] (g : Cut A I J K t 1) (d : I.Nodup)
    (f : ∀ j ∈ J, prod I (fun i => A i j) = s) :
    Cut A I J (rest I K) (I.length-t) s := by
  obtain ⟨e,b,rfl,u⟩ := g
  have l := rest_length d e b
  refine ⟨d.filter _,fun _ hi => (mem_rest.mp hi).1,by omega,?_⟩
  intro j hj
  have q := f j hj
  rwa [← prod_perm (rest_perm d e b),prod_append,u _ hj,Rat.one_mul] at q

open Design

def Quads (A : Matrix α β) (I : List α) (J : List β) (E : List α) (capacity : Nat) :=
  ∀ k ≤ capacity, ∃ K, Cut A I J K (4*k) 1 ∧ ∀ i ∈ K, i ∉ E

theorem quad_builder {G : List γ} (d : G.Nodup)
    (f : γ → Bool → Bool → α)
    (inj : ∀ a b i j u v, f a i u = f b j v → a = b ∧ i = j ∧ u = v)
    (on : ∀ a ∈ G, ∀ i u, f a i u ∈ I ∧ f a i u ∉ E)
    (pos : ∀ a ∈ G, ∀ j ∈ J,
      A (f a false false) j * A (f a false true) j *
      (A (f a true false) j * A (f a true true) j) = 1) :
    Quads A I J E G.length := by
  intro k hk
  let T := G.take k
  let S := pairs T (pairs bits bits)
  let g := fun x : γ × Bool × Bool => f x.1 x.2.1 x.2.2
  have dt : T.Nodup := d.take
  have db : bits.Nodup := by decide
  have z : (S.map g).Nodup := by
    refine nodup_map ?_ (pairs_nodup dt (pairs_nodup db db))
    rintro ⟨a,i,u⟩ ⟨b,j,v⟩ e
    obtain ⟨rfl,rfl,rfl⟩ := inj a b i j u v e; rfl
  have loc : ∀ x ∈ S.map g, x ∈ I ∧ x ∉ E := by
    intro x hx
    obtain ⟨⟨a,i,u⟩,ha,rfl⟩ := List.mem_map.mp hx
    exact on a (List.take_subset k G (mem_pairs.mp ha).1) i u
  refine ⟨_,⟨z,fun x hx => (loc x hx).1,?_,?_⟩,fun x hx => (loc x hx).2⟩
  · simp [S,T,bits,Nat.min_eq_left hk,Nat.mul_comm]
  intro j hj
  rw [prod_map,prod_pairs,prod_congr (g := fun _ => 1) (fun a ha => ?_),prod_one]
  simpa only [prod_pairs,bits,g,prod_nil,prod_cons,Rat.mul_one] using
    pos a (List.take_subset k G ha) j hj

theorem all_sizes [DecidableEq α] {cap : Nat}
    (d : I.Nodup) (h : Cut A I J E 9 (-1)) (g : Quads A I J E cap)
    (f : ∀ j ∈ J, prod I (fun i => A i j) = -1)
    (l : I.length%4 = 1) (p : I.length ≤ 8*cap+1)
    (n : Nat) (r : 9 ≤ n) (u : n ≤ I.length) (v : n%4 = 1) :
    ∃ K, Cut A I J K n (-1) := by
  by_cases a : n ≤ 4*cap+9
  · obtain ⟨K,b,c⟩ := g ((n-9)/4) (by omega)
    rw [show n = 9+4*((n-9)/4) by omega]
    exact ⟨_,h.add b c⟩
  obtain ⟨K,b,_⟩ := g ((I.length-n)/4) (by omega)
  rw [show n = I.length-4*((I.length-n)/4) by omega]
  exact ⟨_,b.complement d f⟩

end FJ.MaxDet
