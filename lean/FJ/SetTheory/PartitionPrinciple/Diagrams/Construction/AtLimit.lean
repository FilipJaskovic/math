import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Tower
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Carried

/-! There are no new points at a union, but a later stage may have
created divisors of old points. Prove persistence at the union for the
records, and capture of arbitrary countable requests there. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

variable {P Q R T U V : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
  [Monoid U] [Order Q] [Mul Q] [System Q U]
  [Monoid V] [Order R] [Mul R] [System R V]

namespace Pass

def Preserves (u : Pass P Q) : Prop :=
  ∀ {D : Request P T} {m}, D.Carried m → (u.send D).Carried (u.high.run m)

theorem Preserves.comp {u : Pass P Q} {v : Pass Q R} (a : u.Preserves)
    (b : v.Preserves) : (u.onward v).Preserves := fun h => b (a h)

variable {u : Pass P Q} {D : Request P T} {m : P}

/-- It suffices to have factorizations covering the two sorts separately. -/
theorem glue (u : Pass P Q)
    (lo : ∀ y : U, ∃ (W S : Type 1) (_ : Monoid W) (_ : Order S) (_ : Mul S)
      (_ : System S W) (a : Pass P S) (b : Pass S Q) (x : W),
      a.Preserves ∧ u = a.onward b ∧ y = b.low.run x)
    (hi : ∀ y : Q, ∃ (W S : Type 1) (_ : Monoid W) (_ : Order S) (_ : Mul S)
      (_ : System S W) (a : Pass P S) (b : Pass S Q) (x : S),
      a.Preserves ∧ u = a.onward b ∧ y = b.high.run x) : u.Preserves := by
  intro A m h
  refine ⟨?_,?_,u.allowed.mpr h.accepts,?_,fun i => u.high.mono (h.includes i),?_,?_,?_⟩
  · intro k; rw [u.active,u.upper,h.active k]
  · intro k; rw [u.stop,u.active,u.upper,h.horizontal k]
  · rw [u.stop,←h.aligns,u.prod h.accepts]; rfl
  · intro f k n
    obtain ⟨W,S,r,t,g,z,a,b,x,l,rfl,rfl⟩ := hi f
    obtain ⟨j,c,d⟩ := (l h).profile x (b.high.cmp.mp k) (fun i w => n i (b.high.mono w))
    refine ⟨_,b.high.keep c,?_⟩
    change root (b.high.run j) = root (b.send (a.send A)).stop
    rw [b.stop,b.active,b.active,d]
  · intro e f k n
    obtain ⟨W,S,r,t,g,z,a,b,x,l,rfl,rfl⟩ := hi f
    obtain ⟨j,c,d⟩ := (l h).strong e x (b.high.cmp.mp k) (fun i w => n i (b.high.mono w))
    refine ⟨_,b.high.keep c,?_⟩
    change endpt (b.high.run j) = endpt (b.send (a.send A)).stop
    rw [b.stop,b.upper,b.upper,d]
  change Trace (endpt (u.high.run A.alpha)) _ _ _
  rw [u.stop,u.upper,u.upper,u.upper]
  refine ⟨fun k => h.test.apart (u.low.cmp.mp k),?_⟩
  intro y r k p q c
  obtain ⟨W,S,w,t,g,z,a,b,x,l,rfl,rfl⟩ := lo y
  obtain ⟨e,d,j,f⟩ := b.low.refine p (show b.low.run (a.low.run (endpt m)) ≤ _ from q)
  have m' := (l h).test
  change Trace (endpt (a.high.run A.alpha)) _ _ _ at m'
  rw [a.stop,a.upper,a.upper,a.upper] at m'
  obtain ⟨i,n⟩ := m'.early (b.low.cmp.mp k) d j (fun v => c (trans (b.low.mono v) f))
  exact ⟨i,by change b.low.run x ≤ (b.send (a.send A)).pathVal i
              rw [b.atPath]; exact b.low.mono n⟩


theorem ext {a b : Pass P Q} (l : ∀ x, a.low.run x = b.low.run x)
    (h : ∀ x, a.high.run x = b.high.run x) : a = b := by
  cases a with
  | mk x y =>
    cases b with
    | mk x' y' =>
      cases x
      cases x'
      cases y
      cases y'
      cases funext l
      cases funext h
      rfl

theorem reflect (u : Pass P Q) (A : Request Q U)
    {α β E : P} {path : Nat → P}
    (a : u.high.run α = A.alpha) (b : u.high.run β = A.beta)
    (e : u.high.run E = A.ret) (c : ∀ n, u.high.run (path n) = A.row n) :
    ∃ B, u.send B = A := by
  have t : root α = endpt α := u.low.inj (by rw [←u.active,←u.upper,a,A.fullA])
  have r : root β = endpt β := u.low.inj (by rw [←u.active,←u.upper,b,A.fullB])
  have g : root E = endpt E := u.low.inj (by rw [←u.active,←u.upper,e,A.fullE])
  have d : endpt β ≠ 1 := fun h => A.b (by rw [←b,u.upper,h,u.unit])
  have f : endpt E ≠ 1 := fun h => A.e (by rw [←e,u.upper,h,u.unit])
  have i : endpt (path 0) = 1 := u.low.inj (by rw [←u.upper,c,A.first,u.unit])
  have v : ∀ n, path n ≤ α :=
    fun n => u.high.cmp.mp (by rw [a,c]; exact A.under n)
  have k : ∀ {i j}, i ≤ j → path i ≤ path j :=
    fun h => u.high.cmp.mp (by rw [c,c]; exact A.mono h)
  have h : A.horizontal = true → ∃ n, root (path n) = root α := by
    intro l
    obtain ⟨n,x⟩ := A.reached l
    exact ⟨n,u.low.inj (by rw [←u.active,←u.active,a,c,x])⟩
  refine ⟨⟨α,β,E,t,r,g,d,f,path,i,v,k,A.horizontal,h⟩,?_⟩
  have v' : (fun n => u.high.run (path n)) = A.row := funext c
  unfold send
  dsimp only
  simp only [a,b,e,v']

end Pass


variable {I : Type 1} [Index I] {i j k : I}
namespace Tower
variable (D : Tower I)

theorem factor (a : i ≤ j) :
    D.inclusion i = (D.next a).onward (D.inclusion j) :=
  Pass.ext (fun x => (D.lowMap a x).symm) (fun x => (D.highMap a x).symm)

theorem carried (i : I) (h : ∀ {j} (p : i ≤ j), (D.next p).Preserves) :
    (D.inclusion i).Preserves := by
  apply Pass.glue
  · intro x
    obtain ⟨j,p,y,e⟩ := D.bottom.above i x
    exact ⟨D.T j,D.P j,inferInstance,inferInstance,inferInstance,inferInstance,
      D.next p,D.inclusion j,y,h p,D.factor p,e⟩
  intro x
  obtain ⟨j,p,y,e⟩ := D.top.above i x
  exact ⟨D.T j,D.P j,inferInstance,inferInstance,inferInstance,inferInstance,
    D.next p,D.inclusion j,y,h p,D.factor p,e⟩

def Long (I : Type 1) [Index I] := ∀ f : Nat → I, ∃ i : I, ∀ n, f n ≤ i

theorem catchList (long : Long I) (f : Nat → D.A) :
    ∃ i, ∃ g : Nat → D.P i, ∀ n, D.put i (g n) = f n := by
  let a (n : Nat) := (D.single (f n)).choose
  let b (n : Nat) : D.P (a n) := (D.single (f n)).choose_spec.choose
  obtain ⟨i,z⟩ := long a
  exact ⟨i,fun n => (D.next (z n)).high.run (b n),
    fun n => (D.highMap (z n) (b n)).trans (D.single (f n)).choose_spec.choose_spec.symm⟩

theorem capture (long : Long I) (A : Request D.A D.H) :
    ∃ i, ∃ B : Request (D.P i) (D.T i), (D.inclusion i).send B = A := by
  obtain ⟨i,a,b,c,e,f,g⟩ := D.three A.alpha A.beta A.ret
  obtain ⟨j,y,h⟩ := D.catchList long A.row
  obtain ⟨k,p,q⟩ := Index.later i j
  exact ⟨k,(D.inclusion k).reflect A ((D.highMap p a).trans e.symm)
    ((D.highMap p b).trans f.symm) ((D.highMap p c).trans g.symm)
    (fun n => (D.highMap q (y n)).trans (h n))⟩

end Tower
end
end DiagramStage

#print axioms DiagramStage.Tower.carried
#print axioms DiagramStage.Tower.capture
