import FJ.Combinatorics.MaximalDeterminants.Orthogonal

/-! Regular rank-one Grams. The two margins, the inverse, and their effect
on arbitrary corner deletions and individual sign changes. -/

namespace FJ.MaxDet

variable {α β : Type}

def rowSum (J : List β) (A : Matrix α β) := fun i => total J (A i)
def colSum (I : List α) (A : Matrix α β) := rowSum I (transpose A)
def RankOneGram [DecidableEq α] (I : List α) (J : List β) (A : Matrix α β) (a : Rat) :=
  ∀ i ∈ I, ∀ k ∈ I, gram J A i k = a * δ i k + 1

variable [DecidableEq α] {I : List α} {J : List β} {A : Matrix α β} {a s : Rat}

theorem RankOneGram.det_sq (h : RankOneGram I J A a) (d : I.Nodup) (e : J.Nodup)
    (len : I.length = J.length) (ha : a ≠ 0) :
    minor A I J * minor A I J = a ^ I.length * (1 + I.length * (1 / a)) := by
  rw [← gram_det e _ _ len,det,minor_congr h]
  exact det_const_update d a 1 ha

theorem RankOneGram.gram_sum (h : RankOneGram I J A a) (d : I.Nodup)
    {i : α} (hi : i ∈ I) : FJ.MaxDet.total I (gram J A i) = a + I.length := by
  rw [total_congr (fun k hk => h i hi k hk),total_add,total_const,Rat.mul_one]
  rw [total_congr (g := fun k => δ i k * a) (fun k _ => Rat.mul_comm _ _),
    total_δ d hi (fun _ => a)]

theorem RankOneGram.cross (h : RankOneGram I J A a) (d : I.Nodup)
    {i : α} (hi : i ∈ I) (j : β) :
    mm I (gram J A) A i j = a * A i j + colSum I A j := by
  unfold mm
  rw [total_congr (g := fun k => (a * δ i k + 1) * A k j)
    (fun k hk => by rw [h i hi k hk])]
  simp only [Rat.add_mul,Rat.mul_assoc,Rat.one_mul,total_add,mul_total]
  rw [total_δ d hi (fun k => A k j)]; rfl

theorem RankOneGram.same [DecidableEq β] (h : RankOneGram I J A a)
    (g : RankOneGram J I (transpose A) a) (d : I.Nodup) (e : J.Nodup)
    {i : α} (hi : i ∈ I) {j : β} (hj : j ∈ J) : rowSum J A i = colSum I A j := by
  have t := h.cross d hi j
  have u := g.cross e hj i
  have eq : mm I (gram J A) A i j = mm J (gram I (transpose A)) (transpose A) j i := by
    unfold gram
    rw [mm_assoc]
    exact total_congr fun k _ => by
      change A i k * dot I (transpose A k) (transpose A j) =
        dot I (transpose A j) (transpose A k) * A i k
      rw [dot_comm,Rat.mul_comm]
  change mm J (gram I (transpose A)) (transpose A) j i = a*A i j + rowSum J A i at u
  grind

theorem RankOneGram.margins [DecidableEq β] (h : RankOneGram I J A a)
    (g : RankOneGram J I (transpose A) a) (d : I.Nodup) (e : J.Nodup)
    (p : 0 < I.length) (q : 0 < J.length) :
    ∃ r : Rat, r*r = a + I.length ∧ (∀ i ∈ I, rowSum J A i = r) ∧
        ∀ j ∈ J, colSum I A j = r := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil I (by intro t; simp [t] at p)
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil J (by intro t; simp [t] at q)
  let r := rowSum J A i
  have cc : ∀ l ∈ J, colSum I A l = r := fun _ hl => (h.same g d e hi hl).symm
  have rr : ∀ k ∈ I, rowSum J A k = r := fun _ hk => (h.same g d e hk hj).trans (cc j hj)
  refine ⟨r,?_,rr,cc⟩
  rw [← h.gram_sum d hi]
  change r*r = total I (fun k => total J (fun l => A i l * A k l))
  rw [total_comm I J (fun k l => A i l * A k l)]
  have t (l : β) (hl : l ∈ J) :
      total I (fun k => A i l * A k l) = A i l * r := by
    rw [mul_total]; exact congrArg (A i l * ·) (cc l hl)
  rw [total_congr t,total_mul]; rfl

def regularInverse (A : Matrix α β) (a s : Rat) : Matrix β α :=
  fun j i => (A i j - 1/s) / a

theorem RankOneGram.inverse (h : RankOneGram I J A a) (ha : a ≠ 0) (hs : s ≠ 0)
    (f : ∀ i ∈ I, rowSum J A i = s) : Inverse I J A (regularInverse A a s) := by
  intro i hi k hk
  unfold mm regularInverse
  have sum : total J (fun j => A i j) = s := f _ hi
  have e : total J (fun j => A i j * ((A k j - 1 / s) / a)) =
      (gram J A i k - total J (A i) * (1/s)) / a := by
    rw [Rat.div_def (gram J A i k - total J (A i) * (1/s)) a,← total_mul J (A i) (1/s)]
    unfold gram mm transpose
    rw [← total_sub,← total_mul]; apply total_congr
    intro j _
    rw [Rat.div_def]; grind
  rw [e,h i hi k hk,sum]
  grind

variable [DecidableEq β]

theorem RankOneGram.flip_one (h : RankOneGram I J A a) (ha : a ≠ 0) (hs : s ≠ 0)
    (f : ∀ i ∈ I, rowSum J A i = s) (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {i : α} {j : β} (hi : i ∈ I) (hj : j ∈ J) (z : Sign (A i j)) :
    minor (flip A i j) I J = minor A I J * (1 - 2/a + 2*A i j/(a*s)) := by
  unfold flip edit
  rw [(h.inverse ha hs f).change_entry d e len hi hj,regularInverse]
  have := z.square
  grind

theorem RankOneGram.flip_same_row (h : RankOneGram I J A a) (ha : a ≠ 0) (hs : s ≠ 0)
    (f : ∀ i ∈ I, rowSum J A i = s) (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {i : α} {j k : β} (hi : i ∈ I) (hj : j ∈ J) (hk : k ∈ J)
    (ne : j ≠ k) (z : Sign (A i j)) (t : Sign (A i k)) :
    minor (flip (flip A i j) i k) I J =
      minor A I J * (1 - 4/a + 2*(A i j + A i k)/(a*s)) := by
  rw [flip,flip_at,if_neg (by simp [ne]),flip,(h.inverse ha hs f).change_two d e len hi hi hj hk]
  have := z.square
  have := t.square
  unfold regularInverse
  grind

/-- An arbitrary corner may be rectangular. The index lists of its rows
and columns are independent and need not be initial intervals. -/
theorem Inverse.zero_corner {B : Matrix β α} (h : Inverse I J A B)
    (d : I.Nodup) (e : J.Nodup) (len : I.length = J.length)
    {K : List α} {L : List β} (dk : K.Nodup) (dl : L.Nodup)
    (rk : K ⊆ I) (cl : L ⊆ J) :
    minor (fun i j => if i ∈ K ∧ j ∈ L then 0 else A i j) I J =
      minor A I J * det (fun i j => δ i j - mm K B A i j) L := by
  let X := fun i j => if i ∈ K then -A i j else 0
  have u := h.update d e len dl X δ
  have ex (i : α) (j : β) : A i j + mm L X δ i j = if i ∈ K ∧ j ∈ L then 0 else A i j := by
    by_cases b : j ∈ L
    · rw [mm_right_id dl X i b]
      simp only [X]; split <;> split <;> grind
    · have z : mm L X δ i j = 0 := by
        unfold mm
        rw [total_congr (g := fun _ => 0) (fun y hy => by rw [δ_zero (by grind),Rat.mul_zero])]
        simp
      simp [z,b,Rat.add_zero]
  have eq : ∀ i ∈ L, ∀ j ∈ L, mm I (mm J δ B) X i j = -mm K B A i j := by
    intro i hi j _
    let q := fun k => B i k * A k j
    have le : total I (fun k => if k ∈ K then q k else 0) = total K q := by
      have g : I.Perm (K ++ I.filter (fun k => decide (k ∉ K))) := by
        have dn : (K ++ I.filter (fun k => decide (k ∉ K))).Nodup := by
          exact List.nodup_append.mpr ⟨dk,d.filter _,by simp; grind⟩
        have sub : K ++ I.filter (fun k => decide (k ∉ K)) ⊆ I := by
          intro k hk; rcases List.mem_append.mp hk with b|b
          · exact rk b
          · exact (List.mem_filter.mp b).1
        have sub' : I ⊆ K ++ I.filter (fun k => decide (k ∉ K)) := by
          intro k hk; simp [hk]; grind
        exact perm_of_len d sub' (by
          have a := (total_subset dn sub (f := fun _ => 1) (by intros; decide))
          have b := (total_subset d sub' (f := fun _ => 1) (by intros; decide))
          simp only [total_const,Rat.mul_one] at a b
          exact Rat.natCast_inj.mp (Rat.le_antisymm b a))
      rw [total_perm g,total_append,total_congr (l := K) (g := q) (fun k hk => if_pos hk),
        total_congr (g := fun _ => 0) (fun k hk => if_neg (by simpa using (List.mem_filter.mp hk).2))]
      simp [Rat.add_zero]
    change total I (fun k => mm J δ B i k * X k j) = -total K q
    rw [← le,show -(total I (fun k => if k ∈ K then q k else 0)) =
      total I (fun k => -1 * (if k ∈ K then q k else 0)) by rw [mul_total]; grind]
    apply total_congr
    intro k _
    rw [mm_left_id e B (cl hi)]
    unfold X q
    split <;> grind
  rw [funext (fun i => funext (ex i))] at u
  rw [u]
  exact congrArg (minor A I J * ·) (minor_congr (fun i hi j hj => by rw [eq i hi j hj]; grind))

end FJ.MaxDet
