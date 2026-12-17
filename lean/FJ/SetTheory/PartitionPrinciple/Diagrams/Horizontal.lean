import FJ.SetTheory.PartitionPrinciple.Diagrams.Probe

/-!
Intersections and persistence for the horizontal probe.
The single-step assumptions concern the old monoid and the first
symbol of an irreducible expression. No joins in the new monoid
are assumed. The gate argument also gives the birth-stage descent
used for counting alignments.
-/
namespace HorizontalProbe
open LiftedProbe
open Order (trans)

class Monoid (T : Type 1) extends Order T, Mul T, One T where
  oneMul : ∀ x : T, 1*x = x
  mulOne : ∀ x : T, x*1 = x
  assoc : ∀ x y z : T, x*y*z = x*(y*z)
  leIff : ∀ {x y : T}, x ≤ y ↔ ∃ z, y = x*z
  cancel : ∀ {x y z : T}, x*y = x*z → y = z

variable {T : Type 1} [Monoid T]
open Monoid

theorem append (x y : T) : x ≤ x*y := leIff.mpr ⟨_,rfl⟩
theorem initial (x : T) : 1 ≤ x := leIff.mpr ⟨x,(oneMul x).symm⟩
theorem cancelLe (x : T) {u v : T} : x*u ≤ x*v ↔ u ≤ v := by
  constructor
  · intro h
    obtain ⟨z,k⟩ := leIff.mp h
    rw [assoc] at k
    exact leIff.mpr ⟨z,cancel k⟩
  · intro h
    obtain ⟨z,rfl⟩ := leIff.mp h
    rw [← assoc]
    exact append _ _

theorem prepend {x y j : T} (h : Join x y j) (z : T) :
    Join (z*x) (z*y) (z*j) := by
  refine ⟨(cancelLe z).mpr h.left,(cancelLe z).mpr h.right,?_⟩
  intro w a b
  obtain ⟨v,rfl⟩ := leIff.mp (trans (append z x) a)
  exact (cancelLe z).mpr (h.least ((cancelLe z).mp a) ((cancelLe z).mp b))

/-- After b is appended a new letter becomes old. Without b,
different first letters remain distinct. Old factors are preserved.
Old joins are required only among the old elements. -/
class Step (T : Type 1) [Monoid T] where
  b : T
  prior : T → Prop
  symbol : T → Prop
  length : T → Nat
  base : prior b
  proper : ¬ b ≤ 1
  multiply : ∀ {x y}, prior x → prior y → prior (x*y)
  quotient : ∀ {x y}, prior x → prior y → x ≤ y → ∃ d, prior d ∧ y = x*d
  least : ∀ {x y z}, prior x → prior y → prior z → x ≤ z → y ≤ z →
    ∃ j, prior j ∧ x ≤ j ∧ y ≤ j ∧ ∀ {t}, prior t → x ≤ t → y ≤ t → j ≤ t
  cases : ∀ w, prior w ∨ ∃ s v, symbol s ∧ ¬ b ≤ v ∧ w = s*v ∧ length v < length w
  crossed : ∀ {s}, symbol s → prior (s*b)
  fresh : ∀ {s v}, symbol s → ¬ b ≤ v → ¬ prior (s*v)
  retain : ∀ {s t u v}, symbol s → symbol t → ¬ b ≤ u → ¬ b ≤ v → s*u = t*v → s = t
  divides : ∀ {x s v}, prior x → symbol s → ¬ b ≤ v → x ≤ s*v → x ≤ s
  directed : ∀ {x y s}, prior x → prior y → symbol s → x ≤ s → y ≤ s →
    ∃ c, prior c ∧ x ≤ c ∧ y ≤ c ∧ c ≤ s

open Step
variable [Step T] {x y z r w g s t u v : T}

def Keeps (s r : T) : Prop := ∃ v, ¬ b ≤ v ∧ r = s*v

theorem Keeps.notOld (h : Keeps s r) (ls : symbol s) : ¬ prior r := by
  obtain ⟨_,k,rfl⟩ := h
  exact fresh ls k

theorem Keeps.letter (ls : symbol s) (lt : symbol t) (a : Keeps s r) (c : Keeps t r) :
    s = t := by
  obtain ⟨_,h,e⟩ := a
  obtain ⟨_,k,e'⟩ := c
  exact retain ls lt h k (e.symm.trans e')

theorem Keeps.divisor (a : Keeps s r) (ls : symbol s) (ox : prior x) (h : x ≤ r) :
    x ≤ s := by
  obtain ⟨_,k,rfl⟩ := a
  exact divides ox ls k h

theorem start (s : T) : Keeps s s := ⟨1,proper,(mulOne _).symm⟩

theorem exitSingle (sr : s ≤ r) (n : ¬Keeps s r) : s*b ≤ r := by
  obtain ⟨v,rfl⟩ := leIff.mp sr
  exact (cancelLe _).mpr <| Classical.byContradiction fun k => n ⟨v,k,rfl⟩

theorem someOld (ox : prior x) (oy : prior y) (xr : x ≤ r) (yr : y ≤ r) :
    ∃ u, prior u ∧ x ≤ u ∧ y ≤ u ∧ u ≤ r := by
  rcases Step.cases r with o | ⟨s,v,ls,n,rfl,_⟩
  · exact ⟨_,o,xr,yr,Order.rfl⟩
  obtain ⟨u,ou,xu,yu,us⟩ := directed ox oy ls (divides ox ls n xr) (divides oy ls n yr)
  exact ⟨_,ou,xu,yu,trans us (append s v)⟩

theorem oldJoin (ox : prior x) (oy : prior y) (xr : x ≤ r) (yr : y ≤ r) :
    ∃ j, prior j ∧ Join x y j := by
  obtain ⟨_,ou,xu,yu,_⟩ := someOld ox oy xr yr
  obtain ⟨j,oj,xj,yj,k⟩ := Step.least ox oy ou xu yu
  refine ⟨j,oj,xj,yj,?_⟩
  intro z xz yz
  obtain ⟨_,oc,xc,yc,cz⟩ := someOld ox oy xz yz
  exact trans (k oc xc yc) cz

/-- An exit obtained by multiplying on the right by an old element. -/
structure Exit (s w g : T) : Prop where
  old : prior g
  mul : ∃ a, prior a ∧ g = w*a
  first : ∀ {r}, w ≤ r → ¬Keeps s r → g ≤ r

theorem Exit.above (h : Exit s w g) : w ≤ g := by
  obtain ⟨a,_,e⟩ := h.mul
  exact leIff.mpr ⟨a,e⟩

theorem Exit.descend (h : Exit s w g) (ox : prior x) (k : g ≤ w*x) : prior (w*x) := by
  obtain ⟨a,oa,e⟩ := h.mul
  subst g
  obtain ⟨y,oy,rfl⟩ := quotient oa ox ((cancelLe w).mp k)
  rw [← assoc]
  exact multiply h.old oy

theorem through (h : s*u ≤ r) (k : ¬ Keeps s r) :
    ∃ w, u ≤ w ∧ b ≤ w ∧ r = s*w := by
  obtain ⟨w,rfl⟩ := leIff.mp (trans (append _ _) h)
  exact ⟨w,(cancelLe _).mp h,(cancelLe _).mp (exitSingle (append _ _) k),rfl⟩

/-- The exit for s*u comes from the first old common multiple of u
and b. It is enough for u to have an old gate; u need not be old. -/
theorem exitFrom (ls : symbol s)
    (oj : prior z) (j : Join u b z) (oldRight : ∃ a, prior a ∧ z = u*a) :
    Exit s (s*u) (s*z) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,oa,e⟩ := quotient base oj j.right
    rw [e,←assoc]
    exact multiply (crossed ls) oa
  · obtain ⟨a,oa,e⟩ := oldRight
    exact ⟨a,oa,by rw [e,assoc]⟩
  · intro r sr k
    obtain ⟨_,uw,bw,rfl⟩ := through sr k
    exact (cancelLe _).mpr (j.least uw bw)

theorem exitBounded (m : Nat) (w : T) (lt : length w < m)
    (ls : symbol s) (first : Keeps s w)
    (h : w ≤ r) (nr : ¬ Keeps s r) : ∃ g, Exit s w g := by
  induction m generalizing w s r with
  | zero => omega
  | succ m ih =>
    rcases Step.cases w with o | ⟨t,v,l,n,rfl,lv⟩
    · exact False.elim (first.notOld ls o)
    cases Keeps.letter ls l first ⟨v,n,rfl⟩
    obtain ⟨a,va,ba,_⟩ := through h nr
    rcases Step.cases v with ov | ⟨t',u,lt',b',ev,_⟩
    · obtain ⟨z,oz,j⟩ := oldJoin ov base va ba
      exact ⟨_,exitFrom ls oz j (quotient ov oz j.left)⟩
    have vFirst : Keeps t' v := ⟨u,b',ev⟩
    have leave : ¬ Keeps t' a := by
      intro k
      exact n (trans (k.divisor lt' base ba) (leIff.mpr ⟨u,ev⟩))
    obtain ⟨g,eg⟩ := ih v (by omega) lt' vFirst va leave
    obtain ⟨z,oz,j⟩ := oldJoin eg.old base (eg.first va leave) ba
    have jv : Join v b z := by
      refine ⟨trans eg.above j.left,j.right,?_⟩
      intro x vx bx
      exact j.least (eg.first vx (by
        intro k
        exact n (trans (k.divisor lt' base bx) (leIff.mpr ⟨u,ev⟩)))) bx
    obtain ⟨c,oc,gc⟩ := quotient eg.old oz j.left
    obtain ⟨d,od,vd⟩ := eg.mul
    exact ⟨_,exitFrom ls oz jv ⟨d*c,multiply od oc,by rw [gc,vd,assoc]⟩⟩

theorem exits (l : symbol s) (k : Keeps s w) (wr : w ≤ r) (n : ¬Keeps s r) :
    ∃ g, Exit s w g :=
  exitBounded _ w (Nat.lt_succ_self _) l k wr n

theorem other (ls : symbol s) (lt : symbol t) (k : Keeps s x) (xr : x ≤ r)
    (ne : s ≠ t) (stay : Keeps t r) : x ≤ t := by
  have n : ¬Keeps s r := fun q => ne (Keeps.letter ls lt q stay)
  obtain ⟨g,ex⟩ := exits ls k xr n
  exact trans ex.above (stay.divisor lt ex.old (ex.first xr n))

omit [Step T] in
theorem trivialJoin (h : x ≤ y) : Join x y y := ⟨h,Order.rfl,fun _ k => k⟩

theorem mixed (ox : prior x) (lt : symbol t) (k : Keeps t y)
    (xr : x ≤ r) (yr : y ≤ r) : ∃ j, Join x y j := by
  by_cases hy : x ≤ t
  · obtain ⟨u,_,e⟩ := k
    exact ⟨y,trivialJoin (trans hy (leIff.mpr ⟨u,e⟩))⟩
  have leave : ∀ {z}, x ≤ z → ¬Keeps t z := fun xz q => hy (q.divisor lt ox xz)
  obtain ⟨g,ex⟩ := exits lt k yr (leave xr)
  obtain ⟨j,_,m⟩ := oldJoin ox ex.old xr (ex.first yr (leave xr))
  exact ⟨_,m.left, trans ex.above m.right,fun xz yz => m.least xz (ex.first yz (leave xz))⟩

theorem distinct (ls : symbol s) (lt : symbol t) (xs : Keeps s x) (yt : Keeps t y)
    (ne : s ≠ t) (xr : x ≤ r) (yr : y ≤ r) : ∃ j, Join x y j := by
  by_cases h : x ≤ t
  · obtain ⟨u,_,e⟩ := yt
    exact ⟨y,trivialJoin (trans h (leIff.mpr ⟨u,e⟩))⟩
  by_cases k : y ≤ s
  · obtain ⟨u,_,e⟩ := xs
    exact ⟨x,(trivialJoin (trans k (leIff.mpr ⟨u,e⟩))).symm⟩
  have a : ∀ {z}, x ≤ z → ¬Keeps t z := fun xz stay => h (other ls lt xs xz ne stay)
  have b' : ∀ {z}, y ≤ z → ¬Keeps s z := fun yz stay => k (other lt ls yt yz ne.symm stay)
  obtain ⟨g,u⟩ := exits ls xs xr (b' yr)
  obtain ⟨v,w⟩ := exits lt yt yr (a xr)
  obtain ⟨j,_,l⟩ := oldJoin u.old w.old (u.first xr (b' yr)) (w.first yr (a xr))
  exact ⟨_,trans u.above l.left,trans w.above l.right,
    fun xz yz => l.least (u.first xz (b' yz)) (w.first yz (a xz))⟩

theorem intersectionBounded (n : Nat) (m : length x < n)
    (xr : x ≤ r) (yr : y ≤ r) : ∃ j, Join x y j := by
  induction n generalizing x y r with
  | zero => omega
  | succ n ih =>
    rcases Step.cases x with ox | ⟨s,u,ls,nu,ex,mx⟩ <;>
      rcases Step.cases y with oy | ⟨t,v,lt,nv,ey,_⟩
    · obtain ⟨_,_,j⟩ := oldJoin ox oy xr yr
      exact ⟨_,j⟩
    · exact mixed ox lt ⟨_,nv,ey⟩ xr yr
    · obtain ⟨_,j⟩ := mixed oy ls ⟨_,nu,ex⟩ yr xr
      exact ⟨_,j.symm⟩
    · by_cases ne : s = t
      · subst t x y
        obtain ⟨w,rfl⟩ := leIff.mp (trans (append _ _) xr)
        obtain ⟨_,j⟩ := ih (x := u) (by omega) ((cancelLe _).mp xr) ((cancelLe _).mp yr)
        exact ⟨_,prepend j s⟩
      exact distinct ls lt ⟨_,nu,ex⟩ ⟨_,nv,ey⟩ ne xr yr

theorem intersection (h : Compatible x y) : ∃ j, Join x y j := by
  obtain ⟨_,a,k⟩ := h
  exact intersectionBounded _ (Nat.lt_succ_self _) a k

/-- The previous construction can now be used as the horizontal
structure in the proof for the lifts. -/
@[instance_reducible] def horizontal (T : Type 1) [Monoid T] [Step T] : Horizontal T where
  old := prior
  right := leIff.mp
  mulExt := append
  prefLe := cancelLe
  join := intersection
  oldJoin := by
    intro x y j h ox oy
    obtain ⟨_,oz,m⟩ := oldJoin ox oy h.left h.right
    exact m.unique h ▸ oz

/-- The two conclusions below are phrased for any common multiple
before the stop, without requiring the choice of a join operation. -/
structure Trace (h m z : T) (path : Nat → T) : Prop where
  apart : ¬m ≤ h
  early : ∀ {x r}, x ≤ h → x ≤ r → m ≤ r → ¬z ≤ r → ∃ i, x ≤ path i

theorem boundaryOld (ls : symbol s) (ox : prior x) (n : ¬x ≤ s)
    (sr : s ≤ r) (xr : x ≤ r) : s*b ≤ r :=
  exitSingle sr fun k => n (k.divisor ls ox xr)

theorem boundaryLetter (ls : symbol s) (lt : symbol t) (n : ¬t ≤ s)
    (sr : s ≤ r) (tr : t ≤ r) : s*b ≤ r :=
  exitSingle sr fun k => n (other lt ls (start _) tr (fun e => n (leOfEq e)) k)

theorem atOld (ls : symbol s) (or' : prior r) (sr : s ≤ r) : s*b ≤ r :=
  exitSingle sr fun h => h.notOld ls or'

/-- An old right factor past a closed letter leaves an old root,
and a quotient by that letter at an old root is old. -/
theorem translateOld (ls : symbol s) (h : b ≤ x) :
    prior (s*x) ↔ prior x := by
  constructor
  · intro o
    obtain ⟨v,ov,e⟩ := quotient (crossed ls) o ((cancelLe s).mpr h)
    rw [assoc] at e
    rw [cancel e]
    exact multiply base ov
  · intro o
    obtain ⟨v,ov,rfl⟩ := quotient base o h
    rw [←assoc]
    exact multiply (crossed ls) ov

variable {h m : T} {path : Nat → T}

theorem insertion (sym : symbol m) (oh : prior h) (n : ¬m*b ≤ h)
    (before : ∀ {x}, prior x → x ≤ m → ∃ i, x ≤ path i) :
    Trace h m (m*b) path := by
  have nh : ¬ m ≤ h := fun k => n (atOld sym oh k)
  refine ⟨nh,?_⟩
  intro x r xh xr mr nr
  have stay : Keeps m r := Classical.byContradiction fun k => nr (exitSingle mr k)
  rcases Step.cases x with ox | ⟨s,u,ls,nu,rfl,_⟩
  · exact before ox (stay.divisor sym ox xr)
  have e : s ≠ m := fun a => nh (trans (leOfEq a.symm) (trans (append _ _) xh))
  have leave : ¬Keeps s r := fun k => e (Keeps.letter ls sym k stay)
  obtain ⟨g,eg⟩ := exits ls ⟨u,nu,rfl⟩ xr leave
  obtain ⟨i,k⟩ := before eg.old (stay.divisor sym eg.old (eg.first xr leave))
  exact ⟨i,trans eg.above k⟩

/-- Propagation across a later probe. The old test is needed only
on old divisors and at old common multiples. -/
theorem persist (oh : prior h) (om : prior m) (nh : ¬m ≤ h)
    (previous : ∀ {x r}, prior x → prior r → x ≤ h → x ≤ r → m ≤ r →
      ¬ z ≤ r → ∃ i, x ≤ path i) : Trace h m z path := by
  have early : ∀ {x r}, prior x → x ≤ h → x ≤ r → m ≤ r → ¬ z ≤ r → ∃ i, x ≤ path i := by
    intro x r ox xh xr mr nr
    obtain ⟨v,ov,xv,mv,vr⟩ := someOld ox om xr mr
    exact previous ox ov xh xv mv fun h => nr (trans h vr)
  refine ⟨nh,?_⟩
  intro x r xh xr mr nr
  rcases Step.cases x with ox | ⟨s,u,ls,nu,rfl,_⟩
  · exact early ox xh xr mr nr
  have leaveH : ¬Keeps s h := fun q => q.notOld ls oh
  have leaveR : ¬Keeps s r := fun q =>
    nh (trans (q.divisor ls om mr) (trans (append _ _) xh))
  obtain ⟨g,eg⟩ := exits ls ⟨u,nu,rfl⟩ xh leaveH
  obtain ⟨i,k⟩ := early eg.old (eg.first xh leaveH) (eg.first xr leaveR) mr nr
  exact ⟨i,trans eg.above k⟩

/-- A new divisor x of an old y comes with a gate g below y.
Moving x beyond g by an old suffix strictly lowers its birth stage. -/
theorem gate (oy : prior y) (xy : x ≤ y) (n : ¬prior x) :
    ∃ g, g ≤ y ∧ ∀ {d}, prior d → g ≤ x*d → prior (x*d) := by
  rcases Step.cases x with ox | ⟨s,u,ls,nu,e,_⟩
  · contradiction
  have leave : ¬Keeps s y := fun q => q.notOld ls oy
  obtain ⟨g,ex⟩ := exits ls ⟨u,nu,e⟩ xy leave
  exact ⟨g,ex.first xy leave,fun h => ex.descend h⟩

end HorizontalProbe

#print axioms HorizontalProbe.intersection
#print axioms HorizontalProbe.insertion
#print axioms HorizontalProbe.persist
#print axioms HorizontalProbe.gate
