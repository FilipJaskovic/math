import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
Passage from tests at an individual active root to the existence of
first successful roots. The hypotheses are split into the old lifting
system, the horizontal boundary and local facts about words.
-/
namespace ProbeTests
open LiftedProbe Data Algebra
open Horizontal (old)
open Order (trans)

variable {P H : Type 1} [Horizontal H] [Data P H]

/-- Least only among old lifts, including old lifts at new roots. -/
structure OldResult (f g j : P) : Prop where
  small : size j = 0
  left : f ≤ j
  right : g ≤ j
  least : ∀ {r}, size r = 0 → f ≤ r → g ≤ r → j ≤ r
  horizontal : Join (hor f) (hor g) (hor j)
  root : old (act f) → old (act g) → old (act j)

def Simple (p q : P) : Prop :=
  ((size p = 0 ∧ hor p ≤ hor q) ∨ (letter p ∧ hor p = hor q)) ∧ letter q

class Facts (P : Type 1) (H : Type 1) [Horizontal H] [Data P H]
    (edge : H → H) : Prop where
  oldJoin : ∀ {p q r : P}, act p = act q → size p = 0 → size q = 0 →
    size r = 0 → p ≤ r → q ≤ r → ∃ j, OldResult p q j
  past : ∀ {p : P}, letter p → old (act p) → edge (hor p) ≤ act p
  across : ∀ {p g t : P}, letter p → Front g t → act p = act g → ¬ hor t ≤ hor p →
    edge (hor p) ≤ act p
  still : ∀ {p q : P} {d : H}, letter p → Restricts p q d → letter q
  prior : ∀ {p q q' : P} {d : H}, Simple p q → act p = act q →
    Restricts q q' d → ¬edge (hor q) ≤ d → p ≤ q' → p ≤ q

structure Tests (P : Type 1) (H : Type 1) [Horizontal H] [Data P H]
    (edge : H → H) : Prop where
  oldInside : ∀ {f g r : P}, size f = 0 → size g = 0 → f ≤ r → g ≤ r →
    ∃ u, size u = 0 ∧ f ≤ u ∧ g ≤ u ∧ u ≤ r
  rigid : ∀ {p q r q' : P}, Simple p q → p ≤ r → q ≤ r → Restricts q q' (act r) → p ≤ q'
  shut : ∀ {p : P}, letter p → edge (hor p) ≤ act p → ∃ b, Exit p b

variable {edge : H → H} (h : Tests P H edge)
variable {p q r : P} {d : H}

theorem Simple.le (s : Simple p q) : hor p ≤ hor q :=
  s.1.elim (fun a => a.2) (fun a => leOfEq a.2)

theorem Simple.is (s : Simple p q) : size p = 0 ∨ letter p :=
  s.1.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)

variable [Algebra P H] [Facts P H edge]
include h

omit [Algebra P H] in
theorem oldPair (eq : act p = act q) (sp : size p = 0) (sq : size q = 0)
    (co : Compatible p q) : ∃ j, Result p q j := by
  obtain ⟨r,pr,qr⟩ := co
  obtain ⟨u,su,pu,qu,_⟩ := h.oldInside sp sq pr qr
  obtain ⟨j,k⟩ := Facts.oldJoin (edge := edge) eq sp sq su pu qu
  refine ⟨j,⟨k.left,k.right,?_⟩,k.horizontal,k.root,?_⟩
  · intro v pv qv
    obtain ⟨w,sw,pw,qw,wv⟩ := h.oldInside sp sq pv qv
    exact trans (k.least sw pw qw) wv
  · intro _
    rw [k.small]
    exact Nat.zero_le _

/-- Replace a single letter by the old position obtained by crossing
its boundary. It is enough to consider future old extensions. -/
structure Coefficient (p c : P) (d : H) : Prop where
  bound : p ≤ c
  root : act c = d
  small : size c = 0
  first : ∀ {r}, d ≤ act r → size r = 0 → p ≤ r → c ≤ r

theorem coefficient (s : size p = 0 ∨ letter p) (a : act p ≤ d)
    (closedAt : letter p → edge (hor p) ≤ d) : ∃ c, Coefficient p c d := by
  obtain ⟨p',pp⟩ := restrictTo a
  rcases s with sp | lp
  · refine ⟨p',pp.below,pp.root,Nat.eq_zero_of_le_zero (sp ▸ pp.bound),?_⟩
    exact fun k _ m => takeRest pp m k
  · have lp' := Facts.still (edge := edge) lp pp
    obtain ⟨b,x⟩ := h.shut lp' (by rw [pp.same,pp.root]; exact closedAt lp)
    refine ⟨p'*b,trans pp.below (extendsLeft x.fits),x.same.trans pp.root,x.oldProd,?_⟩
    intro w dw sw pw
    have pw' := takeRest pp pw dw
    have n : ¬ hor w ≤ hor p' := by
      intro k
      exact letterFresh lp' ((Order.antisymm k (horiz pw')) ▸ zeroHor sw)
    exact x.cross (Or.inl ⟨sw,rfl⟩) n pw' Order.rfl

/-- At a common root beyond the boundary there is an old comparison,
although the given common output need not have an old continuation. -/
theorem oldComparison {u v : P} (s : Simple p q)
    (cu : Coefficient p u d) (cv : Coefficient q v d)
    (past : edge (hor q) ≤ d) (dr : d ≤ act r) (pr : p ≤ r) (qr : q ≤ r) :
    ∃ w, size w = 0 ∧ u ≤ w ∧ v ≤ w ∧ act w = act r := by
  obtain ⟨q',qq⟩ := restrictTo (active qr)
  have pq := h.rigid s pr qr qq
  have lq := Facts.still (edge := edge) s.2 qq
  have de : edge (hor q') ≤ act q' := by
    rw [qq.same,qq.root]
    exact trans past dr
  obtain ⟨b,x⟩ := h.shut lq de
  have dw := x.same.trans qq.root
  have k := extendsLeft x.fits
  have z := trans dr (leOfEq dw.symm)
  exact ⟨_,x.oldProd,cu.first z x.oldProd (trans pq k),
    cv.first z x.oldProd (trans qq.below k),dw⟩

theorem afterFailure (s : Simple p q) (eq : act p = act q) (no : ¬p ≤ q)
    (pr : p ≤ r) (qr : q ≤ r) : edge (hor q) ≤ act r := by
  obtain ⟨q',qq⟩ := restrictTo (active qr)
  exact Classical.byContradiction fun n =>
    no (Facts.prior (edge := edge) s eq qq n (h.rigid s pr qr qq))

omit h [Facts P H edge] [Algebra P H] in
theorem immediate {u : P} (s : Simple p q) (pu : p ≤ u) (qu : q ≤ u)
    (e : hor u = hor q) (n : size u ≤ size q)
    (oldAt : old (act q) → old (act u)) (k : ∀ {r}, p ≤ r → q ≤ r → u ≤ r) :
    Result p q u where
  diagram := ⟨pu,qu,k⟩
  horizontal := ⟨trans s.le (leOfEq e.symm),leOfEq e.symm,fun _ t => trans (leOfEq e) t⟩
  root := fun _ a => oldAt a
  bound := fun _ => Nat.le_trans n (Nat.le_add_left _ _)

/-- In either one-letter test, take a least common *old* prefix of
the coefficients at the first root past the boundary. Its root is the
first successful one, and the required prefix is the restricted letter. -/
theorem simplePair (s : Simple p q) (eq : act p = act q)
    (co : Compatible p q) : ∃ j, Result p q j := by
  by_cases y : p ≤ q
  · exact ⟨q,immediate s y Order.rfl rfl (Nat.le_refl _) id (fun _ hq => hq)⟩
  obtain ⟨r,pr,qr⟩ := co
  have cr := afterFailure h s eq y pr qr
  obtain ⟨d,jd⟩ := Horizontal.join ⟨_,active qr,cr⟩
  have pd : act p ≤ d := trans (leOfEq eq) jd.left
  have cd : letter p → edge (hor p) ≤ d := by
    intro lp
    rcases s.1 with ⟨sp,_⟩ | ⟨_,e⟩
    · exact False.elim (letterFresh lp (zeroHor sp))
    rw [e]
    exact jd.right
  obtain ⟨u,cu⟩ := coefficient h s.is pd cd
  obtain ⟨v,cv⟩ := coefficient h (Or.inr s.2) jd.left (fun _ => jd.right)
  obtain ⟨w,sw,uw,vw,_⟩ :=
    oldComparison h s cu cv jd.right (jd.least (active qr) cr) pr qr
  obtain ⟨j,k⟩ :=
    Facts.oldJoin (edge := edge) (cu.root.trans cv.root.symm) cu.small cv.small sw uw vw
  have pj := trans cu.bound k.left
  have qj := trans cv.bound k.right
  obtain ⟨q',qq⟩ := restrictTo (active qj)
  refine ⟨q',immediate s (h.rigid s pj qj qq) qq.below qq.same qq.bound ?_ ?_⟩
  · intro oq
    have od : old d := (jd.symm.lowerOfLe (Facts.past (edge := edge) s.2 oq)).symm ▸ oq
    rw [qq.root]
    exact k.root (cu.root.symm ▸ od) (cv.root.symm ▸ od)
  · intro a pa qa
    have da := jd.least (active qa) (afterFailure h s eq y pa qa)
    obtain ⟨b,sb,ub,vb,eb⟩ := oldComparison h s cu cv jd.right da pa qa
    exact takeRest qq qa (trans (active (k.least sb ub vb)) (leOfEq eb))

theorem rules : Rules P H where
  oldCase := oldPair h
  letterCase := fun eq lp lq e => simplePair h ⟨Or.inr ⟨lp,e⟩,lq⟩ eq
  prefixCase := fun eq sp lq e => simplePair h ⟨Or.inl ⟨sp,e⟩,lq⟩ eq
  closed := fun lp op => h.shut lp (Facts.past (edge := edge) lp op)
  boundary := fun lp fg eq n => h.shut lp (Facts.across (edge := edge) lp fg eq n)

theorem intersection (co : Compatible p q) : ∃ j, Result p q j := by
  letI := rules h
  exact continuation co

end ProbeTests

#print axioms ProbeTests.rules
#print axioms ProbeTests.intersection
