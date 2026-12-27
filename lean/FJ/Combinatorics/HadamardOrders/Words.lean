import FJ.Combinatorics.HadamardOrders.Golay
import FJ.Combinatorics.HadamardOrders.Transfer

/-! Insert a sign word on one interval. Its own norm need not be scalar.
The skew and symmetric squares are tracked separately in Complement. -/
namespace Skew
variable {α : Type} [Index α] [DecidableEq α] {v n q a : Nat}

structure Words (v n q : Nat) (α : Type) [Index α] [DecidableEq α] where
  card : size α = 16^n*v
  pos : α → Fin v
  k : Mat α
  b : Mat α
  d : Mat α
  lift : Mat (Fin v) → Mat α
  kt : kᵀ = -k
  bt : bᵀ = -b
  dt : dᵀ = d
  lt : ∀ U, (lift U)ᵀ = lift Uᵀ
  kk : Square k (1-16^n)
  kb : Anti k b
  kd : Anti k d
  bd : Anti b d
  kl : ∀ {U}, Circ U → Anti k (lift U)
  bl : ∀ {U}, Circ U → Comm b (lift U)
  dl : ∀ {U}, Circ U → Comm d (lift U)
  ll : ∀ {U V}, Circ U → Circ V → Comm (lift U) (lift V)
  sk : ∀ i j, On (pos i = pos j ∧ i ≠ j) (k i j)
  sb : ∀ i j, On (near q (pos i) (pos j) ∧ pos i ≠ pos j) (b i j)
  sd : ∀ i j, On (near q (pos i) (pos j)) (d i j)
  sl : ∀ U i j {p}, On p (U (pos i) (pos j)) → On p (lift U i j)
  zero : lift 0 = 0
  gram : ∀ U V z, U * Uᵀ + V * Vᵀ = z •ₘ 1 →
    lift U * (lift U)ᵀ + lift V * (lift V)ᵀ = (16^n*z) •ₘ 1

namespace Words

def start (v : Nat) : Words v 0 0 (Fin v) where
  card := by simp
  pos := id
  k := 0
  b := 0
  d := 1
  lift := id
  kt := by ext; simp
  bt := by ext; simp
  dt := tr_one
  lt _ := rfl
  kk := by unfold Square; ext; simp
  kb := by unfold Anti; ext; simp
  kd := by unfold Anti; ext; simp
  bd := by unfold Anti; ext; simp
  kl _ := by unfold Anti; ext; simp
  bl _ := by unfold Comm; simp
  dl _ := comm_one _
  ll := Circ.commute
  sk i j := by simp [On]
  sb i j := by simp [On,near,(delta_bounds i j).2,(delta_bounds j i).2,eq_comm]
  sd i j := by simpa [near,(delta_bounds i j).2,(delta_bounds j i).2,eq_comm] using on_one i j
  sl _ _ _ _ e := e
  zero := rfl
  gram _ _ _ e := by simpa using e

def band (q a : Nat) (i j : Fin v) :=
  (q < delta i j ∧ delta i j ≤ q+a) ∨ (q < delta j i ∧ delta j i ≤ q+a)

theorem disjoint {i j : Fin v} (h : 2*(q+a)<v) (e : band q a i j) :
    ¬near q i j ∧ near (q+a) i j ∧ i ≠ j := by
  have u := delta_bounds i j
  have w := delta_bounds j i
  have z := delta_flip i j
  unfold near; unfold band at e
  by_cases t : i = j <;> grind

theorem cover {i j : Fin v} : near q i j ∨ band q a i j ↔ near (q+a) i j := by
  unfold near band
  omega

variable (S : Words v n q α) {U : Mat (Fin v)}

theorem signs (r : Run q a U) (h : 2*(q+a)<v) (i j : F) (x y : α) :
    On (band q a (S.pos x) (S.pos y)) (minus (S.lift U) (i,x) (j,y)) ∧
    On (band q a (S.pos x) (S.pos y)) (plus (S.lift U) (i,x) (j,y)) := by
  have f := (S.sl U x y (r.entries _ _)).scale (signC i j)
  have g := (S.sl U y x (r.entries _ _)).scale (signC j i)
  have z : ¬((q < delta (S.pos x) (S.pos y) ∧ delta (S.pos x) (S.pos y) ≤ q+a) ∧
      (q < delta (S.pos y) (S.pos x) ∧ delta (S.pos y) (S.pos x) ≤ q+a)) := by
    intro e
    have d := (disjoint h (.inl e.1 : band q a (S.pos x) (S.pos y))).2.2
    have := delta_flip _ _ d; omega
  exact ⟨f.add g.neg z,f.add g z⟩

def nextK := R ⊗ S.k + K ⊗ (1 : Mat α)
def nextB (U : Mat (Fin v)) := M ⊗ S.b + minus (S.lift U)
def nextD (U : Mat (Fin v)) := M ⊗ S.d + plus (S.lift U)

theorem newKC (e : Circ U) : Anti S.nextK (C ⊗ S.lift U) :=
  (((show Comm R C from RC).tensorAnti (S.kl e)).swap.add
    ((show Anti K C from KC).tensor (comm_one _)).swap).swap

theorem newKT : S.nextKᵀ = -S.nextK := by
  simp only [nextK,tr_add,tr_tensor,R_tr,S.kt,K_tr,tr_one,tensor_neg,neg_tensor]
  ext; simp; omega

theorem newKM {Z : Mat α} (e : Anti S.k Z) : Anti S.nextK (M ⊗ Z) :=
  (((show Comm R M from RM).tensorAnti e).swap.add
    ((show Anti K M from KM).tensor (comm_one _)).swap).swap

theorem newMC {Z : Mat α} (e : ∀ {V}, Circ V → Comm Z (S.lift V)) (c : Circ U) :
    Anti (M ⊗ Z) (C ⊗ S.lift U) ∧ Anti (M ⊗ Z) (C ⊗ S.lift U)ᵀ := by
  rw [tr_tensor,S.lt]
  exact ⟨(show Anti M C from MC).tensor (e c),(show Anti M Cᵀ from MCt).tensor (e c.transpose)⟩

theorem newTC {V : Mat (Fin v)} (f : Circ V) (e : Circ U) :
    Comm (R ⊗ S.lift V) (C ⊗ S.lift U) ∧ Comm (R ⊗ S.lift V) (C ⊗ S.lift U)ᵀ := by
  rw [tr_tensor,S.lt]
  exact ⟨(show Comm R C from RC).tensor (S.ll f e),
    (show Comm R Cᵀ from RCt).tensor (S.ll f e.transpose)⟩

def step (r : Run q a U) (h : 2*(q+a) < v) : Words v (n+1) (q+a) (F × α) :=
  let c := r.circ
  let f := S.newKC c
  let g := f.transpose_right S.newKT
  {
    card := by simp [F,S.card,Nat.pow_succ]; grind
    pos := fun i => S.pos i.2
    k := S.nextK
    b := S.nextB U
    d := S.nextD U
    lift := fun V => R ⊗ S.lift V
    kt := S.newKT
    bt := by
      simp only [nextB,minus,tr_add,tr_tensor,M_tr,S.bt,tr_neg,tr_tr,tensor_neg]
      ext; simp; omega
    dt := by
      simp only [nextD,plus,tr_add,tr_tensor,M_tr,S.dt,tr_tr]
      ext; simp; omega
    lt V := by simp [R_tr,S.lt]
    kk := by
      have m := (show Square R 16 from R_sq).tensor S.kk
      have t := (show Square K (-15) from K_sq).tensor (sq_one (α:=α))
      apply State.recast (m.add t ((show Anti K R from KR).tensor (comm_one S.k)).swap)
      rw [Int.pow_succ]; grind
    kb := (S.newKM S.kb).add (f.add g.neg)
    kd := (S.newKM S.kd).add (f.add g)
    bd := by
      obtain ⟨p,q⟩ := S.newMC S.bl c
      obtain ⟨u,w⟩ := S.newMC S.dl c
      exact (((comm_self M).tensorAnti S.bd).swap.add (u.add w.neg)).swap.add
        (((p.add q).swap.add (plus_minus _)).swap)
    kl z := (((comm_self R).tensorAnti (S.kl z)).swap.add
      ((show Anti K R from KR).tensor (comm_one _)).swap).swap
    bl z := (((show Comm R M from RM).tensor (S.bl z).swap).add
      ((S.newTC z c).1.add (S.newTC z c).2.neg)).swap
    dl z := (((show Comm R M from RM).tensor (S.dl z).swap).add
      ((S.newTC z c).1.add (S.newTC z c).2)).swap
    ll z t := (comm_self R).tensor (S.ll z t)
    sk i j := on_kstep i.1 j.1 (S.sk i.2 j.2) (congrArg S.pos)
    sb i j := by
      have z := S.signs r h i.1 j.1 i.2 j.2
      have d := @disjoint v q a (S.pos i.2) (S.pos j.2) h
      apply On.change (((S.sb i.2 j.2).scale (signM i.1 j.1)).add z.1 (by grind))
      have m := @cover v q a (S.pos i.2) (S.pos j.2)
      grind
    sd i j := by
      have z := S.signs r h i.1 j.1 i.2 j.2
      have d := @disjoint v q a (S.pos i.2) (S.pos j.2) h
      exact ((((S.sd i.2 j.2).scale (signM i.1 j.1)).add z.2 (by grind)).change cover)
    sl V i j _ e := (S.sl V i.2 j.2 e).scale (signR i.1 j.1)
    zero := by rw [S.zero,tensor_zero]
    gram U V z e := by
      rw [tr_tensor,tr_tensor,tensor_mul,tensor_mul,R_tr,R_sq,← tensor_add,S.gram U V z e,scales]
      rw [Int.pow_succ']; simp [Int.mul_assoc]
  }

end Words
end Skew
