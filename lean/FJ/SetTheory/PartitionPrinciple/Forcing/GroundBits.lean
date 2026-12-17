import FJ.SetTheory.PartitionPrinciple.Forcing.Locality
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Supports

/-! Adding binary conditions with small domains to ground diagram placements.
An index carries its sort implicitly through its orbit under the group.
The size assumptions fresh and extend are used in the ground. The
interface Ground retains only the resulting finite-placement properties. -/
namespace DiagramForcing
open LiftedProbe (Order)
open LiftedProbe.Order (trans)
open DiagramSelection

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]

structure Supply (D I G : Type 1) [Order D] [Group G] [Action G I] [Action G D]
    [OrderedAction G D] extends Sites D I where
  moved : ∀ g : G, ∀ d i, has (g • d) (g • i) ↔ has d i
  fresh : ∀ t x y, ∃ g : G, ∀ i, has t i →
    ¬ has t (g • i) ∧ ¬ has x (g • i) ∧ ¬ has y (g • i)
  extend : ∀ s r (f : I → I), (∀ i, has s i ∨ has r i → ∃ g : G, g • i = f i) →
    (∀ i j, has s i ∨ has r i → has s j ∨ has r j → f i = f j → i = j) →
    ∃ g : G, ∀ i, has s i ∨ has r i → g • i = f i

structure Ground (D I G : Type 1) [Order D] [Group G] [Action G I] [Action G D]
    [OrderedAction G D] extends Sites D I where
  moved : ∀ g : G, ∀ d i, has (g • d) (g • i) ↔ has d i
  rigidity : ∀ g : G, ∀ d, toSites.Fix d g → g • d = d
  spare : toSites.Spare G
  patch : toSites.Patch G
  amalgamate : ∀ {p x y}, p ≤ x → p ≤ y → toSites.Separated p x y →
    ∃ w, x ≤ w ∧ y ≤ w
  triple : ∀ {x y z p s t}, p ≤ y → p ≤ x → toSites.Separated p y x →
    s ≤ z → s ≤ x → toSites.Separated s z x →
    t ≤ y → t ≤ z → toSites.Separated t y z → ∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w

namespace Supply

variable (J : Supply D I G)

theorem spare (t x y : D) (A : I → Prop) (h : ∀ i, A i → J.has t i) :
    ∃ g : G, (∀ i, A i → g • i = i) ∧
      ∀ i, J.has (g • t) i → (J.has x i ∨ J.has y i) → A i := by
  classical
  obtain ⟨b,e⟩ := J.fresh t x y
  let f i := if A i then i else b • i
  have range : ∀ i, J.has t i ∨ J.has t i → ∃ g : G, g • i = f i := by
    intro i _
    by_cases u : A i
    · exact ⟨1,by simp only [Action.ident,f,if_pos u]⟩
    · exact ⟨b,by simp only [f,if_neg u]⟩
  have inj : ∀ i j, J.has t i ∨ J.has t i → J.has t j ∨ J.has t j → f i = f j → i = j := by
    intro i j a d
    have it := a.elim id id
    have jt := d.elim id id
    unfold f
    split <;> split <;> intro k
    · exact k
    · exact False.elim ((e _ jt).1 (k ▸ it))
    · exact False.elim ((e _ it).1 (k.symm ▸ jt))
    · exact actInjective b k
  obtain ⟨g,k⟩ := J.extend t t f range inj
  refine ⟨g,fun i u => (k i (.inl (h _ u))).trans (if_pos u),?_⟩
  intro i v w
  let j := Inv.inv g • i
  have gj : g • j = i := undoAct g _
  have tj := (J.moved g t j).mp (by rwa [gj])
  have fj := (k j (.inl tj)).symm.trans gj
  unfold f at fj
  split at fj
  · exact fj ▸ ‹A j›
  · obtain ⟨_,l,m⟩ := e _ tj
    rw [fj] at l m
    exact False.elim (w.elim l m)

theorem patch {p s r : D} {a b : G} (ha : J.Fix p a) (hb : J.Fix p b)
    (h : J.Separated p s r) (k : J.Separated p (a • s) (b • r)) :
    ∃ g : G, (∀ i, J.has s i → g • i = a • i) ∧ (∀ i, J.has r i → g • i = b • i) := by
  classical
  let f i := if J.has s i then a • i else b • i
  have fs : ∀ i, J.has s i → f i = a • i := fun _ u => if_pos u
  have fr : ∀ i, J.has r i → f i = b • i := by
    intro i hi
    unfold f
    split
    · have u := h i (by assumption) hi
      exact (ha i u).trans (hb i u).symm
    · rfl
  have range : ∀ i, J.has s i ∨ J.has r i → ∃ g : G, g • i = f i := by
    rintro i (e|e)
    · exact ⟨a,(fs i e).symm⟩
    · exact ⟨b,(fr i e).symm⟩
  have cross : ∀ i j, J.has s i → J.has r j → f i = f j → i = j := by
    intro i j u v eq
    rw [fs i u,fr j v] at eq
    have p' := k _ ((J.moved a s i).mpr u) (eq.symm ▸ (J.moved b r j).mpr v)
    have l := actInjective a (ha _ p')
    have m := actInjective b ((hb _ p').trans eq)
    exact l.symm.trans m
  have inj : ∀ i j, J.has s i ∨ J.has r i → J.has s j ∨ J.has r j → f i = f j → i = j := by
    rintro i j (u|u) (v|v) e
    · rw [fs _ u,fs _ v] at e; exact actInjective a e
    · exact cross i j u v e
    · exact (cross j i v u e.symm).symm
    · rw [fr _ u,fr _ v] at e; exact actInjective b e
  obtain ⟨g,l⟩ := J.extend s r f range inj
  exact ⟨g,fun i u => (l i (.inl u)).trans (fs i u),fun i u => (l i (.inr u)).trans (fr i u)⟩

theorem finite : J.toSites.Spare G :=
  fun t x y s r => J.spare t x y (fun i => J.has s i ∨ J.has r i)

end Supply

def Thin (a : I → κ → Bool → Prop) :=
  ∃ J₀ : Type, DiagramStage.Construction.ShortIndex κ J₀ ∧ ∃ f : J₀ → Option (I × κ), ∀ i k b, a i k b → ∃ n, f n = some (i,k)

namespace Thin

variable {a b : I → κ → Bool → Prop}
theorem sub (h : Thin a) (le : ∀ i k v, b i k v → a i k v) : Thin b :=
  let ⟨E,s,f,u⟩ := h
  ⟨E,s,f,fun i k v e => u _ _ _ (le i k v e)⟩

theorem union (h : Thin a) (j : Thin b) : Thin (fun i k v => a i k v ∨ b i k v) := by
  obtain ⟨E,s,f,u⟩ := h
  obtain ⟨L,t,g,w⟩ := j
  refine ⟨E ⊕ L,s.sum t,Sum.elim f g,?_⟩
  rintro i k v (z|z)
  · obtain ⟨n,hn⟩ := u _ _ _ z
    exact ⟨.inl n,hn⟩
  · obtain ⟨n,hn⟩ := w _ _ _ z
    exact ⟨.inr n,hn⟩

theorem moved (h : Thin a) (g : G) : Thin (fun i => a (Inv.inv g • i)) := by
  obtain ⟨E,s,f,u⟩ := h
  refine ⟨E,s,fun n => (f n).map (fun p => (g • p.1,p.2)),?_⟩
  intro i k v z
  obtain ⟨n,hn⟩ := u _ _ _ z
  exact ⟨n,by simp only [hn,Option.map,undoAct]⟩

end Thin

structure Marked (J : Ground D I G) (κ : Type 1) where
  dia : D
  bit : I → κ → Bool → Prop
  clear : ∀ {i k v w}, bit i k v → bit i k w → v = w
  covered : ∀ {i k v}, bit i k v → J.has dia i
  thin : Thin bit

namespace Marked

variable {J : Ground D I G}
variable {p q r s t : Marked J κ}

@[ext] theorem ext (h : p.dia = q.dia)
    (e : ∀ i k v, p.bit i k v ↔ q.bit i k v) : p = q := by
  have w : p.bit = q.bit := funext fun i => funext fun k => funext fun v => propext (e i k v)
  cases p
  cases q
  simp_all only

structure Extends (p q : Marked J κ) : Prop where
  dia : p.dia ≤ q.dia
  data : ∀ {i k v}, p.bit i k v → q.bit i k v

instance : Order (Marked J κ) where
  le := Extends
  rfl := ⟨Order.rfl,id⟩
  trans pq qt := ⟨trans pq.dia qt.dia,fun h => qt.data (pq.data h)⟩
  antisymm u v := ext (Order.antisymm u.dia v.dia) (fun _ _ _ => ⟨u.data,v.data⟩)

def bare (J : Ground D I G) (κ : Type 1) (d : D) : Marked J κ where
  dia := d
  bit _ _ _ := False
  clear := fun h => h.elim
  covered := fun h => h.elim
  thin := ⟨Nat,DiagramStage.Construction.ShortIndex.nat,fun _ => none,fun _ _ _ h => h.elim⟩

def restrict (t p : Marked J κ) : Marked J κ where
  dia := p.dia
  bit i k v := J.has p.dia i ∧ t.bit i k v
  clear a b := t.clear a.2 b.2
  covered a := a.1
  thin := t.thin.sub (fun _ _ _ e => e.2)

def act (g : G) (p : Marked J κ) : Marked J κ where
  dia := g • p.dia
  bit i := p.bit (Inv.inv g • i)
  clear := p.clear
  covered := by
    intro i k v e
    have u := (J.moved g p.dia _).mpr (p.covered e)
    rwa [undoAct] at u
  thin := p.thin.moved g

@[simp] theorem actBit (a : G) (p : Marked J κ) (i k v) :
    (act a p).bit (a • i) k v ↔ p.bit i k v := by
  simp only [act,cancelAct]

instance : Action G (Marked J κ) where
  smul := act
  ident p := ext (Action.ident _) fun i k v => by
    have h := actBit (1 : G) p i k v
    rwa [Action.ident i] at h
  compose a b p := ext (Action.compose a b _) fun i k v => by
    let j := Inv.inv (a*b) • i
    have h := actBit (a*b) p j k v
    have u := (actBit a (act b p) (b • j) k v).trans (actBit b p j k v)
    rw [← Action.compose a b] at u
    have q := h.trans u.symm
    rwa [show (a*b) • j = i from undoAct (a*b) i] at q

instance : OrderedAction G (Marked J κ) where
  mono g _ _ e := ⟨OrderedAction.mono g e.dia,fun h => e.data h⟩

structure Face (p t : Marked J κ) : Prop where
  le : p ≤ t
  same : ∀ {i k v}, J.has p.dia i → t.bit i k v → p.bit i k v

theorem restrict_le (e : p ≤ t) : p ≤ restrict t p :=
  ⟨Order.rfl,fun h => ⟨p.covered h,e.data h⟩⟩

theorem restrict_face (e : p ≤ t) : Face (restrict t p) t :=
  ⟨⟨e.dia,fun h => h.2⟩,fun u v => ⟨u,v⟩⟩

theorem restrict_chain (e : p ≤ s) (t : Marked J κ) : Face (restrict t p) (restrict t s) :=
  ⟨⟨e.dia,fun h => ⟨J.mono e.dia h.1,h.2⟩⟩,fun u v => ⟨u,v.2⟩⟩

theorem face_act (h : Face p t) (g : G) : Face (g • p) (g • t) := by
  refine ⟨OrderedAction.mono g h.le,?_⟩
  intro i k v e b
  apply h.same _ b
  apply (J.moved g p.dia _).mp
  rw [undoAct]
  exact e

theorem fixed (p : Marked J κ) (g : G) (h : J.Fix p.dia g) : g • p = p := by
  apply ext (J.rigidity _ _ h)
  intro i k v
  change p.bit (Inv.inv g • i) k v ↔ _
  constructor
  · intro u
    have e := h _ (p.covered u)
    rw [undoAct] at e
    rwa [← e] at u
  · intro u
    rwa [h.inv _ (p.covered u)]


def Agree (p q : Marked J κ) := ∀ {i k v w}, p.bit i k v → q.bit i k w → v = w

theorem agree (f : Face p t) (h : p ≤ s) (e : J.Separated p.dia t.dia s.dia) :
    Agree t s := by
  intro i k v w a b
  have u := e i (t.covered a) (s.covered b)
  exact s.clear (h.data (f.same u a)) b

theorem Agree.flip (h : Agree p q) : Agree q p := fun a b => (h b a).symm

def merge (p q : Marked J κ) (d : D) (h : p.dia ≤ d) (u : q.dia ≤ d)
    (m : Agree p q) : Marked J κ where
  dia := d
  bit i k v := p.bit i k v ∨ q.bit i k v
  clear := by
    rintro i k v w (a|a) (b|b)
    · exact p.clear a b
    · exact m a b
    · exact m.flip a b
    · exact q.clear a b
  covered f := f.elim (fun a => J.mono h (p.covered a)) (fun b => J.mono u (q.covered b))
  thin := p.thin.union q.thin

theorem mergeBoth {d : D} (h : p.dia ≤ d) (u : q.dia ≤ d) (m : Agree p q) :
    p ≤ merge p q d h u m ∧ q ≤ merge p q d h u m :=
  ⟨⟨h,Or.inl⟩,⟨u,Or.inr⟩⟩

theorem pairGlue {x y : Marked J κ} (h : Face p x) (u : p ≤ y)
    (e : J.Separated p.dia x.dia y.dia) : ∃ w, x ≤ w ∧ y ≤ w := by
  obtain ⟨d,xd,yd⟩ := J.amalgamate h.le.dia u.dia e
  exact ⟨_,mergeBoth xd yd (agree h u e)⟩

theorem tripleGlue {x y z : Marked J κ} (py : Face p y) (px : p ≤ x)
    (e : J.Separated p.dia y.dia x.dia) (sz : Face s z) (sx : s ≤ x)
    (f : J.Separated s.dia z.dia x.dia) (ty : Face t y) (tz : t ≤ z)
    (k : J.Separated t.dia y.dia z.dia) : ∃ w, x ≤ w ∧ y ≤ w ∧ z ≤ w := by
  obtain ⟨d,xd,yd,zd⟩ := J.triple py.le.dia px.dia e sz.le.dia sx.dia f ty.le.dia tz.dia k
  have a : Agree y x := agree py px e
  have b : Agree z x := agree sz sx f
  have c : Agree y z := agree ty tz k
  let w := merge y z d yd zd c
  have u : Agree w x := fun h v => Or.elim h (fun l => a l v) (fun l => b l v)
  obtain ⟨wx,xx⟩ := mergeBoth (d := d) Order.rfl xd u
  obtain ⟨yw,zw⟩ := mergeBoth yd zd c
  exact ⟨_,xx,trans yw wx,trans zw wx⟩

/-- From a placement system satisfying only the two- and three-diagram
amalgamations and the index supply, derive all hypotheses of support descent. -/
def space (J : Ground D I G) (κ : Type 1) : Space (Marked J κ) I G where
  has p := J.has p.dia
  mono e := J.mono e.dia
  moved g p := J.moved g p.dia
  rigidity g p := fixed p g
  spare t x y s r := J.spare t.dia x.dia y.dia s.dia r.dia
  patch := fun {p s r a b} => J.patch (p := p.dia) (s := s.dia) (r := r.dia) (a := a) (b := b)
  face := Face
  face_le := Face.le
  face_move := face_act
  two := fun a b e => pairGlue a b e
  three := fun a b c d e f g h i => tripleGlue a b c d e f g h i
  cut := restrict
  cut_base := restrict_le
  cut_face := restrict_face
  cut_chain := fun e _ => restrict_chain e _
  cut_sites := fun _ _ h => h

end Marked
end DiagramForcing

#print axioms DiagramForcing.Supply.patch
#print axioms DiagramForcing.Marked.space
