import FJ.Combinatorics.HadamardOrders.Widen

/-! Separate the two delayed halves of a packet by an interval of length b. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false

variable {α β : Type} {a b h : Nat} [Index α] [DecidableEq α] [Index β] [DecidableEq β]

def flank (b : Nat) (c : Bool) (i : Fin a) : Fin (2*a+b) :=
  ⟨i.val + if c then a+b else 0, by split <;> omega⟩

def coreAt (a : Nat) (j : Fin b) : Fin (2*a+b) := ⟨a+j.val,by omega⟩

theorem cover (t : Fin (2*a+b)) :
    (∃ i c, t = flank b c i) ∨ ∃ j, t = coreAt a j := by
  by_cases e : t.val < a
  · exact .inl ⟨⟨t.val,e⟩,false,rfl⟩
  by_cases q : t.val < a+b
  · exact .inr ⟨⟨t.val-a,by omega⟩, by apply Fin.ext; simp only [coreAt];omega⟩
  exact .inl ⟨⟨t.val-(a+b),by omega⟩,true,by apply Fin.ext; simp [flank];omega⟩

theorem disjoint (i : Fin a) (c : Bool) (j : Fin b) :
    flank b c i ≠ coreAt a j := by
  cases c <;> simp [Fin.ext_iff,flank,coreAt] <;> omega

theorem flank_unique (i k : Fin a) (c d : Bool) :
    flank b c i = flank b d k ↔ i = k ∧ c = d := by
  cases c <;> cases d <;> simp [Fin.ext_iff,flank] <;> omega

theorem core_unique (j k : Fin b) :
    coreAt a j = coreAt a k ↔ j = k := by simp [Fin.ext_iff,coreAt]

def rev (i : Fin h) : Fin h := ⟨h-1-i.val,by omega⟩

@[simp] theorem rev_rev (i : Fin h) : rev (rev i) = i := by
  apply Fin.ext; simp only [rev];omega

theorem rev_flank (i : Fin a) (c : Bool) :
    rev (flank b c i) = flank b (!c) (rev i) := by
  apply Fin.ext; cases c <;> simp [flank,rev] <;> omega

theorem rev_core (j : Fin b) : rev (coreAt a j) = coreAt a (rev j) := by
  apply Fin.ext; simp only [rev,coreAt];omega

private theorem pieces (f : Fin (2*a+b) → Mat α) :
    total f = (total fun i => total fun c => f (flank b c i)) +
      total (fun j => f (coreAt a j)) := by
  let row (t s : Fin (2*a+b)) := if t = s then f t else 0
  have one (s : Fin (2*a+b)) : total (fun t => row t s) = f s := by
    rw [total_at_one s (fun t => row t s) (by intro i ne; simp [row,ne])]
    simp [row]
  have split (t : Fin (2*a+b)) :
      f t = (total fun i => total fun c => row t (flank b c i)) +
        total (fun j => row t (coreAt a j)) := by
    rcases cover t with ⟨i,c,rfl⟩|⟨j,rfl⟩
    · simp only [row,if_neg (disjoint _ _ _),total_zero,add_zero,flank_unique]
      rw [total_at_one i,total_at_one c]
      · simp
      · intro d ne; simp [Ne.symm ne]
      · intro k ne; simp [Ne.symm ne,total_zero]
    · simp only [row,if_neg (Ne.symm (disjoint _ _ _)),total_zero,zero_add,core_unique]
      rw [total_at_one j]
      · simp
      · intro k ne; simp [Ne.symm ne]
  conv => lhs; rw [funext split,total_add]
  rw [total_swap (fun t i => total fun c => row t (flank b c i)),
    total_swap (fun t j => row t (coreAt a j))]
  congr 1
  · apply total_congr; intro i
    rw [total_swap (fun t c => row t (flank b c i))]
    exact total_congr fun _ => one _
  · exact total_congr fun _ => one _

theorem total_flank (f : Fin (2*a+b) → Mat α) (e : ∀ j, f (coreAt a j) = 0) :
    total f = total fun i => total fun c => f (flank b c i) := by
  rw [pieces];simp only [e,total_zero,add_zero]

theorem total_core (f : Fin (2*a+b) → Mat α) (e : ∀ c i, f (flank b c i) = 0) :
    total f = total fun j => f (coreAt a j) := by
  rw [pieces];simp only [e,total_zero,zero_add]

theorem on_intervals (f : Bool → Fin a → Mat α) (g : Fin b → Mat α) :
    ∃ U : Fin (2*a+b) → Mat α, (∀ c i, U (flank b c i) = f c i) ∧
      ∀ j, U (coreAt a j) = g j := by
  classical
  have choose (t : Fin (2*a+b)) : ∃ X : Mat α,
      (∀ c i, t = flank b c i → X = f c i) ∧ ∀ j, t = coreAt a j → X = g j := by
    rcases cover t with ⟨i,c,rfl⟩|⟨j,rfl⟩
    · exact ⟨f c i,fun d k e => by rw [← (flank_unique _ _ _ _).mp e |>.1,
        ← (flank_unique _ _ _ _).mp e |>.2],fun j e => (disjoint _ _ _ e).elim⟩
    · exact ⟨g j,fun c i e => (disjoint _ _ _ e.symm).elim,
        fun k e => congrArg g ((core_unique _ _).mp e)⟩
  exact ⟨fun t => Classical.choose (choose t),
    fun c i => (Classical.choose_spec (choose _)).1 c i rfl,
    fun j => (Classical.choose_spec (choose _)).2 j rfl⟩

structure Outer (F : Fin a → A α) (U : Fin (2*a+b) → A α) : Prop where
  active : ∀ c i, U (flank b c i) = arm (α:=α) c * F i
  zero : ∀ j, U (coreAt a j) = 0

structure Inner (G : Fin b → A β) (V : Fin (2*a+b) → A β) : Prop where
  active : ∀ j, V (coreAt a j) = G j
  zero : ∀ c i, V (flank b c i) = 0

theorem Inner.normal {G : Fin b → A β} {V : Fin (2*a+b) → A β} (P : Inner G V)
    {n : Int} (H : Normal G n) : Normal V n := by
  intro φ
  have eq (j k : Fin b) :
      ((coreAt a k).val:Int)-(coreAt a j).val = (k.val:Int)-j.val := by
    simp only [coreAt];omega
  unfold cross
  rw [total_core _ (by intro c i; simp [P.zero,scale_zero,total_zero])]
  refine Eq.trans (total_congr fun j => ?_) (H φ)
  rw [total_core _ (by intro c i; simp [P.zero,scale_zero])]
  simp only [P.active,eq]

theorem Outer.pair {F : Fin a → A α} {U : Fin (2*a+b) → A α} (P : Outer F U)
    (φ : Int → Int) (i j : Fin a) :
    (total fun c => total fun d =>
      φ (((flank b d j).val:Int)-(flank b c i).val) •ₘ
        ((U (flank b c i))ᵀ * U (flank b d j))) =
    2 •ₘ (φ ((j.val:Int)-i.val) •ₘ ((F i)ᵀ * F j)) := by
  have e (c : Bool) :
      ((flank b c j).val:Int)-(flank b c i).val = (j.val:Int)-i.val := by
    simp only [flank];omega
  have prod (c d : Bool) :
      (U (flank b c i))ᵀ * U (flank b d j) =
        (F i)ᵀ * ((arm (α:=α) c)ᵀ * arm d) * F j := by
    simp only [P.active,tr_mul,assoc]
  simp only [total_bool,e,prod,arms_disjoint (by decide : false ≠ true),
    arms_disjoint (by decide : true ≠ false),mul_zero,zero_mul,scale_zero,zero_add,add_zero]
  rw [← scale_add,← add_mul,← mul_add,arms_partition,mul_scale,mul_one,scale_mul]
  ext;simp only [scale_at];grind

theorem Outer.normal {F : Fin a → A α} {U : Fin (2*a+b) → A α} (P : Outer F U)
    {n : Int} (H : Normal F n) : Normal U (2*n) := by
  intro φ
  unfold cross
  rw [total_flank _ (by intro j; simp [P.zero,scale_zero,total_zero])]
  have d (i : Fin a) (c : Bool) :=
    total_flank (a:=a) (b:=b) (fun t => φ ((t.val:Int)-(flank b c i).val) •ₘ
      ((U (flank b c i))ᵀ * U t)) (by intro j; simp [P.zero,scale_zero])
  simp only [d]
  have r : 2 •ₘ cross F F φ = (2*n*φ 0) •ₘ 1 := by rw [H,scale_twice,Int.mul_assoc]
  refine Eq.trans ?_ r
  simp only [cross,← total_scale]
  apply total_congr; intro i
  rw [total_swap (fun c j => total fun d =>
    φ (((flank b d j).val:Int)-(flank b c i).val) •ₘ
      ((U (flank b c i))ᵀ * U (flank b d j)))]
  exact total_congr (P.pair φ i)

end Skew.Poly
