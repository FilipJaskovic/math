import FJ.Combinatorics.MaximalDeterminants.Additive

/-! Line-sum and entry congruences for the additive span. -/

namespace FJ.MaxDet

variable {α β : Type}

def ModTwo (x y : Rat) := ∃ z : Int, x = y + 2*(z : Rat)
def SameLines (I : List α) (J : List β) (W : Matrix α β) :=
  ∀ i ∈ I, ∀ k ∈ I, ModFour (total J (W i)) (total J (W k))

def Compatible (I : List α) (J : List β) (W : Matrix α β) :=
  (∃ e : Nat, e ≤ 1 ∧ ∀ i ∈ I, ∀ j ∈ J, ModTwo (W i j) e) ∧
  SameLines I J W ∧ SameLines J I (transpose W)

theorem ModFour.refl (x : Rat) : ModFour x x := ⟨0,by simp; grind⟩
theorem ModFour.symm {x y : Rat} (h : ModFour x y) : ModFour y x := by
  obtain ⟨z,rfl⟩ := h; exact ⟨-z,by rw [Rat.intCast_neg]; grind⟩

theorem ModFour.trans {x y z : Rat} (h : ModFour x y) (g : ModFour y z) : ModFour x z := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

theorem ModFour.add {x y u v : Rat} (h : ModFour x y) (g : ModFour u v) : ModFour (x+u) (y+v) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

theorem ModFour.sub {x y u v : Rat} (h : ModFour x y) (g : ModFour u v) : ModFour (x-u) (y-v) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,by rw [Rat.intCast_sub]; grind⟩

theorem ModTwo.add {x y u v : Rat} (h : ModTwo x y) (g : ModTwo u v) : ModTwo (x+u) (y+v) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

theorem ModTwo.trans {x y z : Rat} (h : ModTwo x y) (g : ModTwo y z) : ModTwo x z := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by rw [Rat.intCast_add]; grind⟩

theorem Sign.odd {x : Rat} (h : Sign x) : ModTwo x 1 := by
  rcases h with rfl|rfl
  · exact ⟨0,by decide +kernel⟩
  exact ⟨-1,by decide +kernel⟩

theorem ModFour.total_congr {I : List α} {x y : α → Rat}
    (h : ∀ i ∈ I, ModFour (x i) (y i)) : ModFour (total I x) (total I y) := by
  induction I with
  | nil => exact .refl _
  | cons i I ih =>
    exact (h i (by simp)).add (ih fun _ hi => h _ (List.mem_cons_of_mem _ hi))

variable {I : List α} {J : List β} {A B W : Matrix α β}

theorem Signs.uniform_iff (s : Signs A I J) : Uniform I J A ↔ SameLines I J A := by
  constructor
  · intro h i hi k hk
    obtain ⟨z,q⟩ := (signs_mod_four (s i hi) (s k hk)).mp (h i hi k hk)
    exact ⟨z,by grind⟩
  intro h i hi k hk
  obtain ⟨z,q⟩ := h i hi k hk
  exact (signs_mod_four (s i hi) (s k hk)).mpr ⟨z,by grind⟩

theorem SameLines.add (h : SameLines I J A) (g : SameLines I J B) :
    SameLines I J (fun i j => A i j+B i j) := by
  intro i hi k hk
  rw [total_add,total_add]; exact (h i hi k hk).add (g i hi k hk)

theorem SameLines.sub (h : SameLines I J A) (g : SameLines I J B) :
    SameLines I J (fun i j => A i j-B i j) := by
  intro i hi k hk
  rw [total_sub,total_sub]; exact (h i hi k hk).sub (g i hi k hk)

theorem SameLines.congr (h : SameLines I J A) (t : ∀ i ∈ I, ∀ j ∈ J, ModFour (A i j) (B i j)) :
    SameLines I J B := fun i hi k hk =>
  ((ModFour.total_congr (t i hi)).symm.trans (h i hi k hk)).trans (ModFour.total_congr (t k hk))

theorem Compatible.congr (h : Compatible I J A) (t : ∀ i ∈ I, ∀ j ∈ J, A i j = B i j) :
    Compatible I J B := by
  obtain ⟨⟨u,n,q⟩,s,p⟩ := h
  exact ⟨⟨u,n,fun i hi j hj => by rw [← t i hi j hj]; exact q i hi j hj⟩,
    s.congr (fun i hi j hj => by rw [t i hi j hj]; exact .refl _),
    p.congr (fun j hj i hi => by rw [transpose,transpose,t i hi j hj]; exact .refl _)⟩

theorem Compatible.next (s : Signs A I J) (a : SameLines I J A) (b : SameLines J I (transpose A))
    (h : Compatible I J B) : Compatible I J (fun i j => A i j+B i j) := by
  obtain ⟨⟨u,n,q⟩,f,g⟩ := h
  refine ⟨⟨1-u,by omega,?_⟩,a.add f,b.add g⟩
  intro i hi j hj
  apply ((s i hi j hj).odd.add (q i hi j hj)).trans
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl
  · exact ⟨0,by decide +kernel⟩
  exact ⟨1,by decide +kernel⟩

theorem HSum.compatible [DecidableEq α] [DecidableEq β] {r : Nat} (h : HSum I J W r)
    (d : I.Nodup) (e : J.Nodup) (n : 0 < I.length) (l : I.length = J.length) (m : J.length%4 = 0) :
    Compatible I J W := by
  obtain ⟨L,rfl,u,t⟩ := h
  refine Compatible.congr (A := msum L id) ?_ t
  clear t
  induction L with
  | nil =>
    exact ⟨⟨0,by decide,fun _ _ _ _ => ⟨0,by change (0 : Rat) = _; simp; grind⟩⟩,
      fun _ _ _ _ => .refl _,fun _ _ _ _ => .refl _⟩
  | cons B L ih =>
    have b := u B (by simp)
    have c := b.transposed d e l (by omega)
    exact (ih (fun _ hi => u _ (List.mem_cons_of_mem _ hi))).next b.1
      (b.1.uniform_iff.mp (b.uniform m)) (c.1.uniform_iff.mp (c.uniform (by omega)))

end FJ.MaxDet
