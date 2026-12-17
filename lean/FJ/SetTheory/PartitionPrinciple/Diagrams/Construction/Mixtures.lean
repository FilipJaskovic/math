import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Margins

/-! Mixing the old heights on finitely many copies. Repeated averaging
gives positive rational weights without a finite-sum library. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
noncomputable section
namespace Heights

variable {X Y Z : Type 1} [Order X] [Order Y] [Order Z]

structure Part (X : Type 1) [Order X] where
  active : X → Prop
  height : X → Rat
  cost : X → Rat
  zero : ∀ x, 0 ≤ height x
  pos : ∀ x, active x → 0 < height x
  small : ∀ x, height x < 1
  charged : ∀ x, 0 < cost x
  bounded : ∀ x, cost x ≤ 1
  rule : ∀ {x y}, x ≤ y → ¬y ≤ x →
    ∃ b : Rat, 0 ≤ b ∧ height x + b ≤ height y ∧ (active y → height x + b < height y) ∧
      ∀ u, active u → u ≤ y → ¬u ≤ x → cost u ≤ b

namespace Part

def blank (X : Type 1) [Order X] : Part X where
  active _ := False
  height _ := 0
  cost _ := 1
  zero _ := Rat.le_refl
  pos _ h := h.elim
  small _ := by decide
  charged _ := by decide
  bounded _ := Rat.le_refl
  rule _ _ := ⟨0,Rat.le_refl,by grind,fun h => h.elim,fun _ h => h.elim⟩

def mix (a b : Part X) : Part X where
  active x := a.active x ∨ b.active x
  height x := (a.height x + b.height x)/2
  cost x := min (a.cost x) (b.cost x)/2
  zero x := by have h := a.zero x; have k := b.zero x; grind
  pos x := by
    have h := a.zero x; have k := b.zero x
    rintro (u|u)
    · have p := a.pos x u; grind
    have p := b.pos x u; grind
  small x := by have h := a.small x; have k := b.small x; grind
  charged x := by have h := a.charged x; have k := b.charged x; grind
  bounded x := by have h := a.bounded x; grind
  rule := by
    intro x y l n
    obtain ⟨p,d,e,f,h⟩ := a.rule l n
    obtain ⟨q,r,t,v,k⟩ := b.rule l n
    refine ⟨(p+q)/2,by grind,by grind,?_,?_⟩
    · rintro (w|w)
      · have m := f w; grind
      have m := v w; grind
    rintro u (w|w) m z
    · have c := h u w m z; grind
    have c := k u w m z; grind

def finish (a : Part X) (h : ∀ x, a.active x) (x : X) : Weight :=
  ⟨a.height x,a.cost x,a.pos x (h x),a.small x,a.charged x,a.bounded x⟩

theorem sound (a : Part X) (h : ∀ x, a.active x) : Sound (a.finish h) := by
  intro x y l n
  obtain ⟨p,t,_,s,k⟩ := a.rule l n
  exact ⟨p,t,s (h y),fun u => k u (h u)⟩

variable {L : Type 1} (f : L → Part X)

def many : List L → Part X
  | [] => blank X
  | i::t => (f i).mix (many t)

theorem supported {i : L} {t : List L} {x : X} (l : i ∈ t) (u : (f i).active x) :
    (many f t).active x := by
  induction t with
  | nil => cases l
  | cons a t ih =>
    rcases List.mem_cons.mp l with rfl|k
    · exact Or.inl u
    exact Or.inr (ih k)

end Part


namespace Mixing
open MergerWords
variable {L T : Type 1} [Monoid T] [Joins T] (D : Prescription L T)
  {w : T → Weight} (s : Sound w) (i : L)

def inside (x : D.Space) := ∃ u, D.atPoint i u = x

def val (x : D.Space) : T := by
  classical
  exact if h : inside D i x then h.choose else 1

omit [Joins T] in
theorem represents {x : D.Space} (l : inside D i x) : D.atPoint i (val D i x) = x := by
  unfold val
  rw [dif_pos l]
  exact l.choose_spec

theorem upwards {x y : D.Space} (a : inside D i x) (l : x ≤ y) : inside D i y :=
  D.layer.upper a l

theorem comparison {x y : D.Space} (a : inside D i x) (b : inside D i y) :
    x ≤ y ↔ val D i x ≤ val D i y := D.layer.within (represents D i a) (represents D i b)

def height (w : T → Weight) (x : D.Space) : Rat := by
  classical
  exact if inside D i x then (w (val D i x)).height else 0

def cost (w : T → Weight) (x : D.Space) := min (w (val D i x)).cost ((w 1).height/2)

def component (s : Sound w) : Part D.Space where
  active := inside D i
  height := height D i w
  cost := cost D i w
  zero x := by
    unfold height
    split
    · exact Rat.le_of_lt (w _).pos
    exact Rat.le_refl
  pos x h := by unfold height; rw [if_pos h]; exact (w _).pos
  small x := by
    unfold height
    split
    · exact (w _).small
    decide
  charged x := by
    unfold cost
    have l := (w (val D i x)).charged
    have t := (w 1).pos
    grind
  bounded x := by unfold cost; have l := (w (val D i x)).bounded; grind
  rule := by
    intro x y a b
    unfold height cost
    by_cases r : inside D i y
    · rw [if_pos r]
      by_cases l : inside D i x
      · rw [if_pos l]
        obtain ⟨v,h,t,k⟩ := s ((comparison D i l r).mp a)
          (fun p => b ((comparison D i r l).mpr p))
        refine ⟨v,h,Rat.le_of_lt t,fun _ => t,?_⟩
        intro z u m n
        have e := k _ ((comparison D i u r).mp m) (fun p => n ((comparison D i u l).mpr p))
        grind
      rw [if_neg l]
      have g := (w 1).pos
      have t := s.mono (initial (val D i y))
      exact ⟨(w 1).height/2,by grind,by grind,by grind,fun _ _ _ _ => by grind⟩
    have l := fun u => r (upwards D i u a)
    rw [if_neg r,if_neg l]
    exact ⟨0,Rat.le_refl,by grind,fun k => (r k).elim,
      fun _ u h => (r (upwards D i u h)).elim⟩

theorem mix (s : Sound w) (t : List L) (cover : ∀ i, i ∈ t) :
    ∃ h : D.Space → Weight, Sound h := by
  let f := fun i => component D i s
  have a (x : D.Space) : (Part.many f t).active x := by
    obtain ⟨i,u,k⟩ := D.layer.cover x
    exact Part.supported f (cover i) ⟨u,k⟩
  exact ⟨_,Part.sound _ a⟩

end Mixing
end Heights
end
end DiagramStage

#print axioms DiagramStage.Heights.Mixing.mix
