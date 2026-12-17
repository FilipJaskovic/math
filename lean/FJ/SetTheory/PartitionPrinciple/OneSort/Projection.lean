import FJ.SetTheory.PartitionPrinciple.OneSort.Interval
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.StageUnion

/-! Forget the vertical data after each extension. A scalar trace suffices
to transport a probe on the interval system. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits source)
noncomputable section
namespace Construction.Plain
variable {P Q T U : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  [Monoid U] [Joins U] [Order Q] [Mul Q] [System Q U]
variable {a : P} {D : Request P T} {u : Pass P Q}


def project (s : Simple P) (u : Pass P Q) : Pass P (Interval U) where
  low := u.low
  high := {
    run p := collapse (u.high.run p)
    cmp := fun {x y} => ⟨fun h => s.reflects
      (u.low.cmp.mp (by rw [←u.upper,←u.upper];exact h.1))
      (u.low.cmp.mp (by rw [←u.active,←u.active];exact h.2)),
      fun k => monotone (u.high.mono k)⟩
    refine := by
      intro x y z p q
      obtain ⟨l,a,b,c⟩ := u.low.refine
        (x:=endpt x) (y:=endpt y) (z:=z.atX) (by rw [←u.upper];exact p.1)
        (by rw [←u.upper];exact q.1)
      obtain ⟨r,d,e,f⟩ := u.low.refine
        (x:=root x) (y:=root y) (z:=z.atY) (by rw [←u.active];exact p.2)
        (by rw [←u.active];exact q.2)
      obtain ⟨v,k,g,t⟩ := u.low.refine (trans c z.legal) f
      obtain ⟨w,m,n⟩ := s.interval k
      refine ⟨w,s.reflects (trans a (leOfEq m.symm)) (trans d (trans g (leOfEq n.symm))),
        s.reflects (trans b (leOfEq m.symm)) (trans e (trans g (leOfEq n.symm))),?_,?_⟩
      · change endpt (u.high.run w) ≤ z.atX
        rw [u.upper,m]; exact c
      change root (u.high.run w) ≤ z.atY
      rw [u.active,n]; exact t }
  mul := u.mul
  unit := u.unit
  active := u.active
  upper := u.upper
  prod h := (congrArg collapse (u.prod h)).trans (collapse_mul (u.allowed.mpr h))

theorem atLimit {I : Type 1} [Index I] (d : Tower I) (s : ∀ i, Simple (d.P i)) :
    Simple d.A where
  reflects := by
    intro x y u v
    obtain ⟨i,p,q,rfl,rfl⟩ := d.pair x y
    change d.ends _ ≤ d.ends _ at u
    change d.active _ ≤ d.active _ at v
    rw [d.endsPut,d.endsPut,d.cmp] at u
    rw [d.activePut,d.activePut,d.cmp] at v
    exact d.order.mpr ((s i).reflects u v)
  full := by
    intro t
    obtain ⟨i,x,rfl⟩ := d.enter t
    obtain ⟨p,e,w⟩ := (s i).full x
    exact ⟨d.put i p,(d.endsPut p).trans (congrArg _ e),(d.activePut p).trans (congrArg _ w)⟩

def Saturated (D : Request P T) :=
  D.horizontal = false → ∀ i, ∃ j, root (D.row i) ≤ endpt (D.row j)

theorem saturated (s : Simple P) (b : D.Carried a) : Saturated D := by
  intro k i
  obtain ⟨p,e,w⟩ := s.full (root (D.row i))
  have y := System.active (b.includes i)
  have m := s.reflects (x:=p) (y:=a) (by rw [e,←b.active k]; exact y)
    (by rw [w]; exact y)
  have n := System.active (D.under i)
  have t := s.reflects (x:=p) (y:=D.alpha) (by rw [e,←D.fullA];exact n) (by rw [w];exact n)
  apply Classical.byContradiction
  intro z
  obtain ⟨j,h,r⟩ := b.profile p t (fun i g => z ⟨i,trans (leOfEq e.symm) (System.hor g)⟩)
  apply D.b
  apply smaller (x:=endpt a)
  rw [←System.mulEnd b.accepts,b.aligns,←D.stopRoot,←r,←b.active k]
  exact System.active (h.least m Order.rfl)

omit [Joins U] in
theorem Saturated.send (n : Saturated D) (u : Pass P Q) : Saturated (u.send D) := by
  intro b i
  obtain ⟨j,t⟩ := n b i
  exact ⟨j,by change root (u.high.run _) ≤ endpt (u.high.run _)
              rw [u.active,u.upper]; exact u.low.mono t⟩

theorem Saturated.missed {A : Request (Interval U) U} (w : Saturated A)
    {f : Interval U} (v : f ≤ A.alpha) (z : ∀ n, ¬f ≤ A.row n) :
    ∀ n, ¬(if A.horizontal then endpt f else root f) ≤ A.pathVal n := by
  intro n k
  unfold Request.pathVal at k
  cases h : A.horizontal with
  | false =>
    simp only [h,Bool.false_eq_true,if_false] at k
    obtain ⟨j,l⟩ := w h n
    exact z j ⟨trans f.legal (trans k l),trans k (trans l (A.row j).legal)⟩
  | true =>
    simp only [h,if_true] at k
    obtain ⟨i,y⟩ := A.reached h
    exact z (max n i) ⟨trans k (System.hor (A.mono (Nat.le_max_left ..))),
      trans v.2 (trans (leOfEq y.symm) (System.active (A.mono (Nat.le_max_right ..))))⟩

theorem projectRecord (s : Simple P) (n : Saturated D) {m : Q}
    (b : (u.send D).Carried m) : ((project s u).send D).Carried (collapse m) := by
  let A := (project s u).send D
  have e : A.stop = collapse (u.send D).stop := by
    rw [Pass.stop]
    exact (congrArg collapse (u.stop D).symm)
  have test : Trace (endpt A.alpha) (endpt (collapse m)) (endpt A.stop) A.pathVal := by
    rw [e]
    exact b.test
  have top : collapse m ≤ A.stop := e.symm ▸ monotone b.le
  have high (f : Interval U) (p : f ≤ A.alpha) (z : ∀ i, ¬f ≤ A.row i)
      (j : Interval U) (h : Join f (collapse m) j) :
      root j = root A.stop ∧ (A.horizontal = true → endpt j = endpt A.stop) := by
    have l := h.least (trans p (System.extend A.fit)) top
    have y := (n.send (project s u)).missed p z
    have t : endpt A.stop ≤ if A.horizontal then endpt j else root j := by
      apply Classical.byContradiction
      intro q
      have g : (if A.horizontal then endpt f else root f) ≤ endpt A.alpha := by
        split
        · exact p.1
        exact trans p.2 (leOfEq A.fullA)
      have k : (if A.horizontal then endpt f else root f) ≤
          (if A.horizontal then endpt j else root j) := by
        split
        · exact h.left.1
        exact h.left.2
      have a : endpt (collapse m) ≤ if A.horizontal then endpt j else root j := by
        split
        · exact h.right.1
        exact trans (collapse m).legal h.right.2
      obtain ⟨i,u⟩ := test.early g k a q
      exact y i u
    constructor
    · apply Order.antisymm l.2
      change root A.stop ≤ root j
      rw [A.stopRoot]
      apply Order.trans t
      split
      · exact j.legal
      exact Order.rfl
    intro c
    rw [if_pos c] at t
    exact Order.antisymm l.1 t
  refine ⟨b.active,?_,b.accepts,?_,fun i => monotone (b.includes i),?_,?_,test⟩
  · intro k
    change root (collapse m) = endpt A.stop
    rw [e]; exact b.horizontal k
  · change collapse m * collapse (u.send D).beta = A.stop
    rw [e,←collapse_mul b.accepts,b.aligns]
  · intro f p z
    obtain ⟨j,h,_⟩ := System.joins ⟨A.stop,trans p (System.extend A.fit),top⟩
    exact ⟨_,h,(high f p z j h).1⟩
  intro k f p z
  obtain ⟨j,h,_⟩ := System.joins ⟨A.stop,trans p (System.extend A.fit),top⟩
  exact ⟨_,h,(high f p z j h).2 k⟩

theorem projectPreserves (s : Simple P) (h : u.Preserves) : (project s u).Preserves :=
  fun b => projectRecord s (saturated s b) (h b)

end Construction.Plain
end
end DiagramStage
