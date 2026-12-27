import FJ.Combinatorics.HadamardOrders.Correlation

/-! The two colour delays and the missing central coefficient in Lemma 2.2. -/
namespace Skew.Poly
open Index
set_option linter.unusedSectionVars false
variable {α β : Type} {h : Nat} [Index α] [DecidableEq α]

def middle (h : Nat) : Fin (4*h+1) := ⟨2*h,by omega⟩

def place (u v : Bool) (i : Fin h) : Fin (4*h+1) :=
  ⟨(if u then 2*h+1 else 0) + 2*i.val + v.toNat,by cases u <;> cases v <;>
    simp <;> omega⟩

theorem place_ne (u v : Bool) (i : Fin h) : place u v i ≠ middle h := by
  cases u <;> cases v <;> simp [Fin.ext_iff,place,middle] <;> omega

theorem place_inj (u v r s : Bool) (i j : Fin h) :
    place u v i = place r s j ↔ u = r ∧ v = s ∧ i = j := by
  cases u <;> cases v <;> cases r <;> cases s <;>
    simp [Fin.ext_iff,place] <;> omega

theorem place_cover (t : Fin (4*h+1)) :
    t = middle h ∨ ∃ u v i, t = place u v i := by
  by_cases e : t.val = 2*h
  · exact .inl (Fin.ext e)
  right
  let u := decide (2*h < t.val)
  let y := t.val - (if u then 2*h+1 else 0)
  have hy : y < 2*h := by unfold y u; split <;> simp_all <;> omega
  refine ⟨u,decide (y%2=1),⟨y/2, by omega⟩,?_⟩
  apply Fin.ext
  simp only [place]
  have z : (decide (y%2=1)).toNat = y%2 := by
    by_cases q : y%2 = 1 <;> simp [q] <;> omega
  rw [z]
  unfold y u; split <;> simp_all <;> omega

private instance [Index β] : Index (Option β) where
  elems := none :: (elems (α:=β)).map some
  nodup := by
    refine List.nodup_cons.mpr ⟨by simp, ?_⟩
    have g (l : List β) (e : l.Nodup) : (l.map some).Nodup := by
      induction l with
      | nil => simp
      | cons x l ih =>
        obtain ⟨hx,hl⟩ := List.nodup_cons.mp e
        simp [hx,ih hl]
    exact g _ nodup
  mem y := by cases y <;> simp [mem]

private def time : Option (Bool × Fin h × Bool) → Fin (4*h+1)
  | none => middle h
  | some (v,i,u) => place u v i

private theorem time_unique (y : Fin (4*h+1)) :
    ∃ x, ∀ t, time (h:=h) t = y ↔ t = x := by
  rcases place_cover y with rfl|⟨u,v,i,rfl⟩
  · refine ⟨none, fun t => ?_⟩
    rcases t with _|⟨a,j,b⟩ <;> simp [time,place_ne]
  · refine ⟨some (v,i,u),fun t => ?_⟩
    rcases t with _|⟨a,j,b⟩
    · simp [time,Ne.symm (place_ne u v i)]
    · simp [time,place_inj]; grind

theorem total_slots (f : Fin (4*h+1) → Mat α) (z : f (middle h) = 0) :
    total f = total (fun v => total (fun i => total (fun u => f (place u v i)))) := by
  rw [← total_reindex time time_unique f]
  have op : total (fun t => f (time t)) =
      f (middle h) + total (fun t : Bool × Fin h × Bool => f (place t.2.2 t.1 t.2.1)) := by
    ext x y
    change sum (none :: elems.map some) (fun t => f (time t) x y) = _
    rw [sum_cons]
    simp [total_at,sum,Function.comp_def,time]
  rw [op,z,zero_add,total_pair]
  exact total_congr fun _ => total_pair _

def w (i j : Bool) : Int := if i && j then -1 else 1

theorem w_sign (i j : Bool) : Sign (w i j) := by cases i <;> cases j <;> decide

def arm (u : Bool) : Mat (Bool × α) :=
  ⟨fun i j => if (u,i.2) = j then w i.1 u else 0⟩

def layer (u v : Bool) (X : Mat (Bool × α)) := arm (α:=α) u * X * (arm (α:=α) v)ᵀ

theorem arm_at (X : Mat (Bool × α)) (u c : Bool) (x : α) (j : Bool × α) :
    (arm (α:=α) u * X) (c,x) j = w c u * X (u,x) j := by
  simp only [mul_at,arm]
  rw [sum_single elems nodup (u,x) (mem _)]
  · simp
  · intro t ne; simp [Ne.symm ne]

theorem layer_at (X : Mat (Bool × α)) (u v c d : Bool) (x y : α) :
    layer u v X (c,x) (d,y) = w c u * X (u,x) (v,y) * w d v := by
  rw [layer,mul_at]
  rw [sum_single elems nodup (v,y) (mem _)]
  · rw [arm_at]; simp [arm]
  · intro t ne; simp [arm,Ne.symm ne]

abbrev A (α : Type) := Mat (Bool × α)

theorem arms_right (u v : Bool) :
    (arm (α:=α) u : A α) * (arm (α:=α) v)ᵀ =
    if u = v then arm u * (arm (α:=α) u)ᵀ else 0 := by
  by_cases e : u = v
  · rw [e,if_pos rfl]
  rw [if_neg e]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [arm_at]; simp [arm,Ne.symm e]

theorem arms_sum :
    arm (α:=α) false * (arm (α:=α) false)ᵀ +
    arm (α:=α) true * (arm (α:=α) true)ᵀ = 2 •ₘ (1 : A α) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [add_at,arm_at,arm_at]
  cases i <;> cases j <;> by_cases e : x = y <;> simp [arm,w,e,eq_comm (a:=y)]

theorem arms_entry (i j u v : Bool) (x y : α) :
    ((arm (α:=α) u)ᵀ * arm (α:=α) v) (i,x) (j,y) =
      if i = u ∧ j = v ∧ x = y ∧ u = v then 2 else 0 := by
  rw [mul_at]
  change sum (pairs [false,true] elems) (fun k : Bool × α =>
    arm u k (i,x) * arm v k (j,y)) = _
  rw [sum_pairs,sum_cons,sum_cons]
  have z (c : Bool) :
      sum elems (fun t => arm u (c,t) (i,x) * arm v (c,t) (j,y)) =
      arm u (c,x) (i,x) * arm v (c,x) (j,y) := by
    apply sum_single elems nodup x (mem x)
    intro t h; simp [arm,h]
  rw [z,z]
  cases u <;> cases v <;> cases i <;> cases j <;> by_cases h : x = y <;>
    simp [arm,w,h,sum]

theorem arms_disjoint {u v : Bool} (ne : u ≠ v) :
    (arm (α:=α) u)ᵀ * arm (α:=α) v = 0 := by
  ext ⟨i,x⟩ ⟨j,y⟩; rw [arms_entry]; simp [ne]

theorem arms_partition :
    (arm (α:=α) false)ᵀ * arm (α:=α) false +
    (arm (α:=α) true)ᵀ * arm (α:=α) true = 2 •ₘ (1 : A α) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [add_at,arms_entry,arms_entry]
  cases i <;> cases j <;> by_cases e : x = y <;> simp [e]

def lag (v w : Bool) (φ : Int → Int) (d : Int) :=
  φ (2*d + w.toNat - v.toNat)

theorem layer_pair (u v r s : Bool) (X Y : A α) :
    (layer u v X)ᵀ * layer r s Y =
    arm (α:=α) v * (Xᵀ * ((arm (α:=α) u)ᵀ * arm (α:=α) r) * Y) *
      (arm (α:=α) s)ᵀ := by simp only [layer,tr_mul,tr_tr,assoc]

theorem layer_sum (φ : Int → Int) (X Y : A α) (i j : Fin h) (v s : Bool) :
    (total fun u => total fun r =>
      φ (((place r s j).val:Int)-(place u v i).val) •ₘ
        ((layer u v X)ᵀ * layer r s Y)) =
      2 •ₘ (arm (α:=α) v *
        (lag v s φ ((j.val:Int)-i.val) •ₘ (Xᵀ * Y)) * (arm (α:=α) s)ᵀ) := by
  have eq (u : Bool) :
      φ (((place u s j).val:Int)-(place u v i).val) =
        lag v s φ ((j.val:Int)-i.val) := by
    unfold lag; apply congrArg φ; simp only [place]; omega
  have z (c : Int) : c •ₘ (0 : A α) = 0 := by ext; simp
  simp only [total_bool,eq,layer_pair,arms_disjoint (by decide : false ≠ true),
    arms_disjoint (by decide : true ≠ false),mul_zero,zero_mul,z,zero_add,add_zero]
  have join (a : Int) (X Y : A α) : a •ₘ X + a •ₘ Y = a •ₘ (X+Y) := by
    ext; simp [Int.mul_add]
  rw [join,← add_mul,← mul_add,← add_mul,← mul_add,arms_partition]
  simp only [mul_scale,scale_mul,mul_one]
  ext; simp only [scale_at];grind

def Spread (F : Fin h → A α) (G : Fin (4*h+1) → A α) :=
  G (middle h) = 0 ∧ ∀ u v i, G (place u v i) = layer u v (F i)

theorem exists_spread (F : Fin h → A α) : ∃ G, Spread F G := by
  let f : Option (Bool × Fin h × Bool) → A α
    | none => 0
    | some (v,i,u) => layer u v (F i)
  let inv (y : Fin (4*h+1)) := Classical.choose (time_unique y)
  have e (x : Option (Bool × Fin h × Bool)) : inv (time x) = x :=
    ((Classical.choose_spec (time_unique (time x)) x).mp rfl).symm
  refine ⟨fun y => f (inv y),?_,?_⟩
  · change f (inv (time none)) = _
    rw [e]
  · intro u v i
    change f (inv (time (some (v,i,u)))) = _
    rw [e]

theorem slots_two (f : Fin (4*h+1) → Fin (4*h+1) → Mat α)
    (z : ∀ i, f (middle h) i = 0) (t : ∀ i, f i (middle h) = 0) :
    (total fun i => total (f i)) =
    total fun v => total fun s => total fun i => total fun j => total fun u =>
      total fun r => f (place u v i) (place r s j) := by
  rw [total_slots (fun i => total (f i)) (by rw [funext z,total_zero])]
  apply total_congr; intro v
  have move (i : Fin h) :
      (total fun u => total (f (place u v i))) =
        total fun s => total fun j => total fun u => total fun r =>
          f (place u v i) (place r s j) := by
    simp only [total_slots _ (t _)]
    rw [total_swap (fun u s => total fun j => total fun r =>
      f (place u v i) (place r s j))]
    exact total_congr fun s => total_swap (fun u j =>
      total fun r => f (place u v i) (place r s j))
  simp only [move]
  exact total_swap _

theorem Spread.normal {F : Fin h → A α} {G : Fin (4*h+1) → A α}
    (S : Spread F G) {n : Int} (H : Normal F n) : Normal G (4*n) := by
  intro φ
  have z (c : Int) : c •ₘ (0 : A α) = 0 := by ext; simp
  unfold cross
  rw [slots_two (fun i j => φ ((j.val:Int)-i.val) •ₘ ((G i)ᵀ * G j))
    (by intro i; simp [S.1,z]) (by intro i; simp [S.1,z])]
  simp only [S.2,layer_sum,total_scale,total_mul,mul_total]
  have sub (v s : Bool) :
      (total fun i => total fun j => lag v s φ ((j.val:Int)-i.val) •ₘ ((F i)ᵀ * F j)) =
        (n*lag v s φ 0) •ₘ 1 := H _
  simp only [sub,total_bool,mul_scale,scale_mul,mul_one,arms_right false true,
    arms_right true false,z,Bool.false_eq_true,Bool.true_eq_false,if_false,add_zero,zero_add]
  have zz (v : Bool) : lag v v φ 0 = φ 0 := by
    unfold lag; apply congrArg; omega
  have join (a : Int) (X Y : A α) : a •ₘ X + a •ₘ Y = a •ₘ (X+Y) := by
    ext; simp [Int.mul_add]
  rw [zz,zz,join,arms_sum]
  ext; simp only [scale_at];grind

end Skew.Poly
