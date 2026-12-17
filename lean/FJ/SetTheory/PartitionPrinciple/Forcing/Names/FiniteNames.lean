import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.StartingPlan

/-! Typed names of finite depth. The set constructor is the relation
between conditions and constituent names, so a name may have arbitrarily
many entries. Pairs and indexed packets stand for the usual ordered
pairs and tagged graphs. No forcing relation is used in this file. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section

inductive Form : Type 2 where
  | check (K : Type 1)
  | pair (u v : Form)
  | packet (K E : Type 1) (u : Form)
  | set (u : Form)

namespace Form

def Raw (C : Type 1) : Form → Type 1
  | .check K => K
  | .pair u v => u.Raw C × v.Raw C
  | .packet K E u => Packet K E (u.Raw C)
  | .set u => C → u.Raw C → Prop

def Val : Form → Type 1
  | .check K => K
  | .pair u v => u.Val × v.Val
  | .packet K E u => Packet K E u.Val
  | .set u => u.Val → Prop

variable {C G : Type 1} [Group G] [Action G C]

def shift (g : G) : (u : Form) → u.Raw C → u.Raw C
  | .check _, x => x
  | .pair u v, x => (u.shift g x.1, v.shift g x.2)
  | .packet _ _ u, x => ⟨x.tag,fun i => u.shift g (x.data i)⟩
  | .set u, T => fun c w => T (Inv.inv g • c) (u.shift (Inv.inv g) w)

def eval (on : C → Prop) : (u : Form) → u.Raw C → u.Val
  | .check _, x => x
  | .pair u v, x => (u.eval on x.1, v.eval on x.2)
  | .packet _ _ u, x => ⟨x.tag,fun i => u.eval on (x.data i)⟩
  | .set u, T => fun v => ∃ c w, on c ∧ T c w ∧ u.eval on w = v

theorem shift_ident (u : Form) (x : u.Raw C) : u.shift (1 : G) x = x := by
  induction u with
  | check => rfl
  | pair u v a b => exact Prod.ext (a _) (b _)
  | packet K E u a => exact Packet.ext rfl (fun i => a _)
  | set u a =>
    have e : Inv.inv (1 : G) = 1 := (Group.right _).symm.trans (Group.left_inv 1)
    exact funext fun c => funext fun w => by simp only [shift,e,Action.ident,a]

theorem shift_mul (g h : G) (u : Form) (x : u.Raw C) :
    u.shift (g*h) x = u.shift g (u.shift h x) := by
  induction u generalizing g h with
  | check => rfl
  | pair u v a b => exact Prod.ext (a g h _) (b g h _)
  | packet K E u a => exact Packet.ext rfl (fun i => a g h _)
  | set u a =>
    have e : Inv.inv (g*h) = Inv.inv h * Inv.inv g := by
      calc Inv.inv (g*h)
        _ = Inv.inv (g*h) * ((g*h) * (Inv.inv h * Inv.inv g)) := by
          rw [Group.assoc g h,← Group.assoc h,Group.right_inv,Group.left,
            Group.right_inv,Group.right]
        _ = _ := by rw [← Group.assoc,Group.left_inv,Group.left]
    exact funext fun c => funext fun w => by simp only [shift,e,Action.compose,a]

theorem cancel (g : G) (u : Form) (x : u.Raw C) :
    u.shift (Inv.inv g) (u.shift g x) = x := by
  rw [← shift_mul,Group.left_inv,shift_ident]

theorem undo (g : G) (u : Form) (x : u.Raw C) :
    u.shift g (u.shift (Inv.inv g) x) = x := by
  rw [← shift_mul,Group.right_inv,shift_ident]


variable {D : Type 1} (Fix : D → G → Prop)
def Supports (r : D) (u : Form) (x : u.Raw C) :=
  ∀ g, Fix r g → u.shift g x = x

/-- This criterion suffices for hereditary symmetry. For a pair
take the union of its two finite lists of supports. -/
def HS (Fix : D → G → Prop) : (u : Form) → u.Raw C → Prop
  | .check _, _ => True
  | .pair u v, x => u.HS Fix x.1 ∧ v.HS Fix x.2
  | .packet _ _ u, x =>
    (∃ r, Supports Fix r (.packet _ _ u) x) ∧ ∀ i, u.HS Fix (x.data i)
  | .set u, T => (∃ r, Supports Fix r (.set u) T) ∧ ∀ c w, T c w → u.HS Fix w

theorem hs_finite (u : Form) (x : u.Raw C) (h : u.HS Fix x) :
    ∃ S : List D, ∀ g, (∀ r ∈ S, Fix r g) → u.shift g x = x := by
  induction u with
  | check => exact ⟨[],fun _ _ => rfl⟩
  | pair u v a b =>
    obtain ⟨S,f⟩ := a x.1 h.1
    obtain ⟨T,k⟩ := b x.2 h.2
    exact ⟨S++T,fun g s => Prod.ext
      (f g (fun r e => s r (List.mem_append.mpr (.inl e))))
      (k g (fun r e => s r (List.mem_append.mpr (.inr e))))⟩
  | packet | set =>
    obtain ⟨r,f⟩ := h.1
    exact ⟨[r],fun g e => f g (e r (List.mem_singleton_self _))⟩

/-- Take all the clauses, including duplicates with the same output. -/
def build {P W : Type 1} (u : Form) (cond : P → C) (emit : P → W → Prop)
    (name : W → u.Raw C) : (Form.set u).Raw C :=
  fun c v => ∃ p w, cond p = c ∧ emit p w ∧ name w = v

variable {P W : Type 1} {u : Form} {cond : P → C} {emit : P → W → Prop}
  {name : W → u.Raw C} {r : D}

theorem build_eval (on : C → Prop) (v : u.Val) :
    (set u).eval on (u.build cond emit name) v ↔
      ∃ p w, on (cond p) ∧ emit p w ∧ u.eval on (name w) = v := by
  constructor
  · rintro ⟨c,z,h,⟨p,w,rfl,e,rfl⟩,k⟩
    exact ⟨p,w,h,e,k⟩
  · rintro ⟨p,w,h,e,k⟩
    exact ⟨_,_,h,⟨p,w,rfl,e,rfl⟩,k⟩

theorem build_shift (g : G) (T : (set u).Raw C)
    (fwd : ∀ p w, emit p w → T (g • cond p) (u.shift g (name w)))
    (bwd : ∀ c v, T c v → u.build cond emit name (Inv.inv g • c) (u.shift (Inv.inv g) v)) :
    (set u).shift g (u.build cond emit name) = T := by
  funext c v
  apply propext
  refine ⟨?_,bwd c v⟩
  rintro ⟨p,w,e,h,k⟩
  have a := fwd p w h
  rwa [e,k,undoAct,undo] at a

theorem build_fixed (g : G)
    (closed : ∀ p w, emit p w → ∃ p' w', cond p' = g • cond p ∧
      emit p' w' ∧ name w' = u.shift g (name w))
    (back : ∀ p w, emit p w → ∃ p' w', cond p' = Inv.inv g • cond p ∧
      emit p' w' ∧ name w' = u.shift (Inv.inv g) (name w)) :
    (set u).shift g (u.build cond emit name) = u.build cond emit name := by
  refine build_shift g _ closed ?_
  rintro _ _ ⟨p,w,rfl,h,rfl⟩
  exact back p w h

theorem build_HS (supp : Supports Fix r (set u) (u.build cond emit name))
    (below : ∀ p w, emit p w → u.HS Fix (name w)) :
    (set u).HS Fix (u.build cond emit name) := by
  refine ⟨⟨r,supp⟩,?_⟩
  rintro _ _ ⟨p,w,rfl,h,rfl⟩
  exact below p w h

end Form
end
end DiagramForcing

#print axioms DiagramForcing.Form.hs_finite
#print axioms DiagramForcing.Form.build_HS
#print axioms DiagramForcing.Form.build_eval
