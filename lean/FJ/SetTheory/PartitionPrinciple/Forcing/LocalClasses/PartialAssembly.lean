import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.Assemble

/-! Choice-free assembly using the partial orbit graphs directly.
A whole family of one-coordinate choices is used only on the alphabet B.
All other selections in this file are by uniquely specifying a graph. -/
namespace Assemble
variable {B E L Z Y A : Type 1}

def Classes (B : Type 1) :=
  ∀ (x : B → Prop) (r : B → B → Prop), (∀ b, x b → r b b) →
    (∀ b c, r b c → x b ∧ x c ∧ r c b) →
    (∀ b c t, r b c → r c t → r b t) →
      ∃ j, Injects (image x r) x j

def kernel (r : B → Z → Prop) (b c : B) := ∃ z, r b z ∧ r c z

def fibre (r : B → Z → Prop) (z : Z) (b : B) := r b z

theorem Classes.partial (s : Classes B) : Reverses B := by
  intro Z r h
  obtain ⟨j,k⟩ := s (dom r) (kernel r)
    (fun _ ⟨z,u⟩ => ⟨z,u,u⟩)
    (fun _ _ ⟨z,u,v⟩ => ⟨⟨z,u⟩,⟨z,v⟩,z,v,u⟩)
    (by
      rintro _ _ _ ⟨z,u,v⟩ ⟨z',w,t⟩
      cases h v w
      exact ⟨z,u,t⟩)
  have same {b z} (a : r b z) : kernel r b = fibre r z := by
    funext i
    apply propext
    constructor
    · rintro ⟨y,v,l⟩
      cases h a v
      exact l
    exact fun l => ⟨z,a,l⟩
  have inside {z b} (t : j (fibre r z) b) : ran r z := by
    obtain ⟨x,⟨w,e⟩,l⟩ := (k.defined _).mpr ⟨b,t⟩
    have m := congrFun ((same e).symm.trans l) x
    exact ⟨x,m.mp e⟩
  refine ⟨fun z => j (fibre r z),?_,fun h => k.within h,fun h g => k.function h g,?_⟩
  · intro z
    constructor
    · rintro ⟨b,v⟩
      exact (k.defined _).mp ⟨b,⟨z,v⟩,same v⟩
    exact fun ⟨_,e⟩ => inside e
  intro z y b u v
  obtain ⟨a,w⟩ := inside u
  exact h w ((congrFun (k.unique u v) a).mp w)

structure PartialCover (E B Z : Type 1) where
  graph : E → B → Z → Prop
  functions : ∀ e, single (graph e)
  covers : ∀ z, ∃ e b, graph e b z

/-- The weakening from one choice to a common wellordered set of
candidates. The graph hitting the candidates need only be partial. -/
def Located (E B : Type 1) :=
  ∀ x : E → B → Prop, (∀ e, ∃ b, x e b) →
    ∃ (L : Type 1) (_ : WellOrdered L) (r : L → B → Prop),
      single r ∧ ∀ e, ∃ l b, r l b ∧ x e b

def Selects (E A : Type 1) :=
  ∀ P : E → A → Prop, (∀ e, ∃ a, P e a) →
    ∃ f : E → A → Prop, single f ∧ (∀ e, ∃ a, f e a) ∧ ∀ e a, f e a → P e a

theorem Located.picks (q : Located E B) : Selects E B := by
  intro x hits
  obtain ⟨L,lo,r,s,t⟩ := q x hits
  let good (e : E) (l : L) := ∃ b, r l b ∧ x e b
  let f (e : E) (b : B) := ∃ l, r l b ∧ x e b ∧ ∀ m, good e m → l ≤ m
  refine ⟨f,?_,?_,fun _ _ ⟨_,_,v,_⟩ => v⟩
  · rintro e a b ⟨l,u,v,w⟩ ⟨m,d,k,p⟩
    cases lo.antisymm (w m ⟨b,d,k⟩) (p l ⟨a,u,v⟩)
    exact s u d
  intro e
  obtain ⟨l,⟨b,g,x⟩,h⟩ := lo.least (good e) (t e)
  exact ⟨b,l,g,x,h⟩


theorem Selects.lift (p : Selects E B) [WellOrdered L] (t : PartialCover L B A) :
    Selects E A := by
  intro x h
  let hit (e : E) (l : L) := ∃ b a, t.graph l b a ∧ x e a
  let best (e : E) (l : L) := ∀ k, hit e k → l ≤ k
  let ask (e : E) (b : B) := ∃ l a, t.graph l b a ∧ x e a ∧ best e l
  have all (e) : ∃ b, ask e b := by
    obtain ⟨a,v⟩ := h e
    obtain ⟨l,b,y⟩ := t.covers a
    obtain ⟨m,⟨c,z,g,u⟩,d⟩ := WellOrdered.least (hit e) ⟨l,b,a,y,v⟩
    exact ⟨c,m,z,g,u,d⟩
  obtain ⟨s,k,d,f⟩ := p ask all
  let out (e : E) (a : A) := ∃ b l, s e b ∧ t.graph l b a ∧ x e a ∧ best e l
  refine ⟨out,?_,?_,?_⟩
  · rintro e a c ⟨b,l,i,u,v,w⟩ ⟨b',m,j,z,y,q⟩
    cases k i j
    cases WellOrdered.antisymm (w m ⟨_,_,z,y⟩) (q l ⟨_,_,u,v⟩)
    exact t.functions _ u z
  · intro e
    obtain ⟨b,g⟩ := d e
    obtain ⟨l,a,v,w,y⟩ := f _ _ g
    exact ⟨a,b,l,g,v,w,y⟩
  rintro _ _ ⟨_,_,_,_,v,_⟩
  exact v

namespace PartialCover
variable [WellOrdered E] (t : PartialCover E B Z) (f : Z → Y)

def reaches (y : Y) (e : E) := ∃ b z, t.graph e b z ∧ f z = y

def earliest (y : Y) (e : E) := t.reaches f y e ∧ ∀ i, t.reaches f y i → e ≤ i

def piece (e : E) (b : B) (z : Z) := t.graph e b z ∧ t.earliest f (f z) e

theorem unique {y i j} (u : t.earliest f y i) (v : t.earliest f y j) : i = j :=
  WellOrdered.antisymm (u.2 _ v.1) (v.2 _ u.1)

theorem equals (e : E) (y : Y) :
    image (ran (t.piece f e)) f y ↔ t.earliest f y e := by
  constructor
  · rintro ⟨z,⟨_,_,a⟩,rfl⟩
    exact a
  rintro ⟨⟨b,z,v,rfl⟩,k⟩
  exact ⟨z,⟨b,v,⟨b,z,v,rfl⟩,k⟩,rfl⟩

include t

theorem reverse (classes : Classes B) (s : Selects E (Y → Z → Prop))
    (onto : ∀ y, ∃ z, f z = y) :
    ∃ j, Injects (fun _ : Y => True) (fun _ : Z => True) j := by
  let good (e : E) := Injects (image (ran (t.piece f e)) f) (ran (t.piece f e))
  have all (e : E) : ∃ j, good e j :=
    transfer classes.partial _ (fun h k => t.functions e h.1 k.1) f
  obtain ⟨choice,one,each,works⟩ := s good all
  let j (y : Y) (z : Z) := ∃ e r, choice e r ∧ r y z
  refine ⟨j,?_,fun _ => trivial,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := onto y
    obtain ⟨e,b,x⟩ := t.covers z
    obtain ⟨k,u,v⟩ := WellOrdered.least (t.reaches f (f z)) ⟨e,b,z,x,rfl⟩
    obtain ⟨l,a⟩ := each k
    obtain ⟨w,m⟩ := ((works _ _ a).defined _).mp ((t.equals f ..).mpr ⟨u,v⟩)
    exact ⟨fun _ => ⟨w,k,l,a,m⟩,fun _ => trivial⟩
  · rintro y z u ⟨e,r,a,k⟩ ⟨v,p,h,b⟩
    have i := (t.equals f e y).mp (((works _ _ a).defined _).mpr ⟨z,k⟩)
    have l := (t.equals f v y).mp (((works _ _ h).defined _).mpr ⟨u,b⟩)
    cases t.unique f i l
    cases one a h
    exact (works _ _ a).function k b
  rintro y u z ⟨e,r,a,k⟩ ⟨v,p,h,b⟩
  obtain ⟨_,_,i⟩ := (works _ _ a).within k
  obtain ⟨_,_,l⟩ := (works _ _ h).within b
  cases t.unique f i l
  cases one a h
  exact (works _ _ a).unique k b

theorem unrestricted [WellOrdered L] (r : PartialCover L B (Y → Z → Prop))
    (classes : Classes B) (loc : Located E B)
    (onto : ∀ y, ∃ z, f z = y) :
    ∃ j, Injects (fun _ : Y => True) (fun _ : Z => True) j :=
  t.reverse f classes (loc.picks.lift r) onto

end PartialCover
end Assemble

#print axioms Assemble.Classes.partial
#print axioms Assemble.PartialCover.unrestricted
