import FJ.Combinatorics.HadamardOrders.Support
namespace Skew

variable {α : Type} [Index α] [DecidableEq α] {v n : Nat}

/-- At step n, k is the repeated skew conference block, b is the sum
of skew terms at shifts ±1,…,±n, d is the symmetric companion, and
t s is the nth tensor power of R tensored with the cyclic shift by s. -/
structure State (v n : Nat) (α : Type) [Index α] [DecidableEq α] where
  card : size α = 16^n * v
  pos : α → Fin v
  k : Mat α
  b : Mat α
  d : Mat α
  t : Fin v → Mat α
  kt : kᵀ = -k
  bt : bᵀ = -b
  dt : dᵀ = d
  tt : ∀ s, (t s)ᵀ = t (-s)
  kk : Square k (1-16^n)
  bb : Square b (-2*n*16^n)
  dd : Square d ((1+2*n)*16^n)
  norm : ∀ s, t s * t (-s) = 16^n •ₘ 1
  kb : Anti k b
  kd : Anti k d
  bd : Anti b d
  kT : ∀ s, Anti k (t s)
  bT : ∀ s, Comm b (t s)
  dT : ∀ s, Comm d (t s)
  tT : ∀ s r, Comm (t s) (t r)
  sk : ∀ x y, On (pos x = pos y ∧ x ≠ y) (k x y)
  sb : ∀ x y, On (near n (pos x) (pos y) ∧ pos x ≠ pos y) (b x y)
  sd : ∀ x y, On (near n (pos x) (pos y) ∧ True) (d x y)
  st : ∀ s x y, On (delta (pos x) (pos y) = s.val) (t s x y)

def base (v : Nat) : State v 0 (Fin v) where
  card := by simp
  pos := id
  k := 0
  b := 0
  d := 1
  t := shift
  kt := by ext; simp
  bt := by ext; simp
  dt := tr_one
  tt := shift_tr
  kk := by unfold Square; rw [zero_mul]; ext; simp
  bb := by unfold Square; rw [zero_mul]; ext; simp
  dd := by simpa using (sq_one (α:=Fin v))
  norm s := by rw [shift_norm]; ext; simp
  kb := by unfold Anti; rw [zero_mul]; ext; simp
  kd := by unfold Anti; simp; ext; simp
  bd := by unfold Anti; simp; ext; simp
  kT s := by unfold Anti; simp; ext; simp
  bT s := by simp [Comm]
  dT s := comm_one _
  tT := shift_comm
  sk x y := by simp [On]
  sb x y := by simp [On,near,(delta_bounds x y).2,(delta_bounds y x).2,eq_comm]
  sd x y := by simpa [near,(delta_bounds x y).2,(delta_bounds y x).2,eq_comm] using on_one x y
  st s x y := by
    rw [shift_at]; by_cases e : delta x y = s.val <;> simp [On,e,Sign]

namespace State
variable (S : State v n α)

def nextK := R ⊗ S.k + K ⊗ (1 : Mat α)
def nextB (s : Fin v) := M ⊗ S.b + minus (S.t s)
def nextD (s : Fin v) := M ⊗ S.d + plus (S.t s)
def nextT (s : Fin v) := R ⊗ S.t s

theorem newKT (s : Fin v) : Anti S.nextK (S.nextT s) :=
  (((comm_self R).tensorAnti (S.kT s)).swap.add
    ((show Anti K R from KR).tensor (comm_one _)).swap).swap

theorem newKC (s : Fin v) :
    Anti S.nextK (C ⊗ S.t s) ∧ Anti S.nextK (C ⊗ S.t s)ᵀ := by
  refine ⟨?_,?_⟩
  · exact (((show Comm R C from RC).tensorAnti (S.kT s)).swap.add
      ((show Anti K C from KC).tensor (comm_one _)).swap).swap
  · rw [tr_tensor,S.tt]
    exact (((show Comm R Cᵀ from RCt).tensorAnti (S.kT (-s))).swap.add
      ((show Anti K Cᵀ from KCt).tensor (comm_one _)).swap).swap

theorem newTC (r s : Fin v) :
    Comm (S.nextT r) (C ⊗ S.t s) ∧ Comm (S.nextT r) (C ⊗ S.t s)ᵀ := by
  rw [tr_tensor,S.tt]
  exact ⟨(show Comm R C from RC).tensor (S.tT r s),
    (show Comm R Cᵀ from RCt).tensor (S.tT r (-s))⟩

theorem newKM {X : Mat α} (e : Anti S.k X) : Anti S.nextK (M ⊗ X) :=
  (((show Comm R M from RM).tensorAnti e).swap.add
    ((show Anti K M from KM).tensor (comm_one _)).swap).swap

theorem newMC {X : Mat α} (e : ∀ s, Comm X (S.t s)) (s : Fin v) :
    Anti (M ⊗ X) (C ⊗ S.t s) ∧ Anti (M ⊗ X) (C ⊗ S.t s)ᵀ := by
  rw [tr_tensor,S.tt]
  exact ⟨(show Anti M C from MC).tensor (e s), (show Anti M Cᵀ from MCt).tensor (e (-s))⟩

theorem newBD (s : Fin v) : Anti (S.nextB s) (S.nextD s) := by
  obtain ⟨h,g⟩ := S.newMC S.bT s
  obtain ⟨p,q⟩ := S.newMC S.dT s
  have a := ((comm_self M).tensorAnti S.bd).swap.add (p.add q.neg)
  have b := ((h.add g).swap.add (plus_minus (S.t s)))
  exact a.swap.add b.swap

theorem recast {X : Mat α} {a b : Int} (h : Square X a) (e : a = b) : Square X b := e ▸ h

theorem newBB (s : Fin v) : Square (S.nextB s) (-2*((n+1 : Nat):Int)*16^(n+1)) := by
  obtain ⟨h,g⟩ := S.newMC S.bT s
  have e := minus_sq (S.t s) (by rw [S.tt]; exact S.norm s)
    (by rw [S.tt,← (show S.t s * S.t (-s) = _ from S.tT s (-s))]; exact S.norm s)
  have a := ((show Square M 16 from M_sq).tensor S.bb).add e (h.add g.neg)
  unfold nextB
  apply recast a
  simp [Int.pow_succ]; grind

theorem newDD (s : Fin v) : Square (S.nextD s) ((1+2*((n+1 : Nat):Int))*16^(n+1)) := by
  obtain ⟨h,g⟩ := S.newMC S.dT s
  have e := plus_sq (S.t s) (by rw [S.tt]; exact S.norm s)
    (by rw [S.tt,← (show S.t s * S.t (-s) = _ from S.tT s (-s))]; exact S.norm s)
  have a := ((show Square M 16 from M_sq).tensor S.dd).add e (h.add g)
  unfold nextD
  apply recast a
  simp [Int.pow_succ]; grind

def step (h : 2*(n+1) < v) : State v (n+1) (F × α) :=
  let s : Fin v := ⟨n+1,by omega⟩
  {
    card := by simp [F,S.card,Nat.pow_succ]; grind
    pos := fun x => S.pos x.2
    k := S.nextK
    b := S.nextB s
    d := S.nextD s
    t := S.nextT
    kt := by
      simp only [nextK,tr_add,tr_tensor,R_tr,S.kt,K_tr,tr_one,tensor_neg,neg_tensor]
      ext; simp; omega
    bt := by
      simp only [nextB,minus,tr_add,tr_tensor,M_tr,S.bt,tr_neg,tr_tr,tensor_neg]
      ext; simp; omega
    dt := by
      simp only [nextD,plus,tr_add,tr_tensor,M_tr,S.dt,tr_tr]
      ext; simp; omega
    tt r := by simp [nextT,R_tr,S.tt]
    kk := by
      have a := (show Square R 16 from R_sq).tensor S.kk
      have b := (show Square K (-15) from K_sq).tensor (sq_one (α:=α))
      have c := (show Anti K R from KR).tensor (comm_one S.k)
      apply recast (a.add b c.swap)
      rw [Int.pow_succ]; grind
    bb := S.newBB s
    dd := S.newDD s
    norm r := by
      unfold nextT
      rw [tensor_mul,R_sq,S.norm,scales,Int.pow_succ,Int.mul_comm]
    kb := (S.newKM S.kb).add ((S.newKC s).1.add (S.newKC s).2.neg)
    kd := (S.newKM S.kd).add ((S.newKC s).1.add (S.newKC s).2)
    bd := S.newBD s
    kT := S.newKT
    bT r := by
      have a := (show Comm R M from RM).tensor (S.bT r).swap
      exact (a.add ((S.newTC r s).1.add (S.newTC r s).2.neg)).swap
    dT r := by
      have a := (show Comm R M from RM).tensor (S.dT r).swap
      exact (a.add ((S.newTC r s).1.add (S.newTC r s).2)).swap
    tT r u := (comm_self R).tensor (S.tT r u)
    sk x y := on_kstep x.1 y.1 (S.sk x.2 y.2) (congrArg S.pos)
    sb x y := by
      have a := on_pair x.1 y.1 (S.t s) h (S.st s x.2 y.2) (S.st s y.2 x.2)
      exact on_extend h ((S.sb x.2 y.2).scale (signM x.1 y.1)) a.2 id
    sd x y := by
      have a := on_pair x.1 y.1 (S.t s) h (S.st s x.2 y.2) (S.st s y.2 x.2)
      exact on_extend h ((S.sd x.2 y.2).scale (signM x.1 y.1)) a.1 (fun _ => trivial)
    st r x y := (S.st r x.2 y.2).scale (signR x.1 y.1)
  }

end State
end Skew
