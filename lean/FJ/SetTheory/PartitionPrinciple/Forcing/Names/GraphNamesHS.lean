import FJ.SetTheory.PartitionPrinciple.Forcing.Names.SymmetricLabels

/-! Every graph is the set name of its ordered pairs. Verify support
under all permutations fixing the placement, and identify its value
with the denotation of the activated clauses. -/
namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection
open Ground (Packet)
noncomputable section
open LocalClasses

variable {D I G κ : Type 1} [Order D] [Group G] [Action G I] [Action G D] [OrderedAction G D]
variable {J : Ground D I G} {q : D} {F : I → κ → Bool} {d : Cone D}

namespace ProductName
open Ground
variable {H W : Type 1} [Group H] [Action H I] [Action H (Above q)]
  {B : Basis H I κ} {u : Form}


def position (p : B.Below × Above q) : Node D I κ := ⟨p.1.val,p.2.val⟩

abbrev Gph (u : Form) (κ : Type 1) := Form.set (.pair u (L κ))

def graph (name : W → u.Raw (Node D I κ)) (E : Clauses B.Below (Above q) W I) :
    (Gph u κ).Raw (Node D I κ) :=
  (Form.pair u (L κ)).build position (fun p w => E p.1 p.2 w.1 w.2)
    (fun w : W × I => (name w.1,label w.2))

def relation (F : I → κ → Bool) (d : Cone D) (T : (Gph u κ).Raw (Node D I κ))
    (x : u.Val) (y : κ → Prop) := (Gph u κ).eval (on F d) T (x,y)

def active (B : Basis H I κ) (F : I → κ → Bool) (b : B.Below) := b.val.Read F

omit [Action H (Above q)] in
theorem graph_value (name : W → u.Raw (Node D I κ)) (E : Clauses B.Below (Above q) W I)
    (t : ∃ r, d.seen r) {f : W → u.Val}
    (e : ∀ w, u.eval (on F d) (name w) = f w) :
    relation F d (graph name E) =
      E.denotation (active B F) (d.above q) f (reads F) := by
  funext x y
  apply propext
  refine Form.build_eval _ _ |>.trans ?_
  constructor
  · rintro ⟨⟨p,r⟩,⟨w,i⟩,⟨h,a⟩,b,k⟩
    change (u.eval (on F d) (name w),(L κ).eval (on F d) (label i)) = (x,y) at k
    rw [e,label_eval t] at k
    exact ⟨p,r,w,i,h,a,b,Prod.mk.inj k⟩
  rintro ⟨p,r,w,i,h,a,b,rfl,rfl⟩
  exact ⟨(p,r),(w,i),⟨h,a⟩,b,Prod.ext (e w) (label_eval t i)⟩

variable (k : Fixing J q H)

theorem bits_move (a : H) (b : Bits I κ) : a • b = k.perm a • b := by
  apply Bits.ext
  intro i l v
  let j := Inv.inv a • i
  have e : a • j = i := undoAct _ _
  have w := Bits.shifted a b j l v
  have x := Bits.shifted (k.perm a) b j l v
  rw [← k.index,e] at x
  rw [e] at w
  exact w.trans x.symm

theorem position_move (a : H) (b : B.Below) (r : Above q) :
    position (B:=B) (a • b,a • r) = k.perm a • position (B:=B) (b,r) := by
  change Node.mk (a • b.val) ((a • r).val) = _
  rw [bits_move k,k.acts]
  rfl

def Exhausts (k : Fixing J q H) := ∀ g, J.Fix q g → ∃ a, k.perm a = g

variable {name : W → u.Raw (Node D I κ)} {E : Clauses B.Below (Above q) W I}

theorem graph_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (sym : ∀ b r w i, E b r w i → u.HS (G:=G) J.Fix (name w))
    (mov : ∀ a b r w i, E b r w i → ∃ v, E (a • b) (a • r) v (a • i) ∧
      name v = u.shift (k.perm a) (name w)) :
    (Gph u κ).HS (G:=G) J.Fix (graph name E) := by
  refine Form.build_HS _ (r:=q) ?_
    (fun p w e => ⟨sym _ _ _ _ e,label_HS (covers w.2)⟩)
  have lift (g : G) (h : J.Fix q g) (p : B.Below × Above q) (z : W × I)
      (e : E p.1 p.2 z.1 z.2) :
      ∃ (s : B.Below × Above q) (y : W × I), position s = g • position p ∧ E s.1 s.2 y.1 y.2 ∧
        (name y.1,label y.2) = (Form.pair u (L κ)).shift g (name z.1,label z.2) := by
    obtain ⟨a,rfl⟩ := fixers g h
    obtain ⟨v,t,eq⟩ := mov a _ _ _ _ e
    refine ⟨(a • p.1,a • p.2),(v,a • z.2),position_move k a _ _,t,Prod.ext eq ?_⟩
    change label (D:=D) (κ:=κ) (a • z.2) = (L κ).shift (k.perm a) (label z.2)
    rw [k.index,label_shift]
  intro g h
  exact Form.build_fixed g (lift g h) (lift _ (Sites.Fix.inv h))


theorem rows_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (faith : ∀ g h : G, (∀ i : I, g • i = h • i) → g = h)
    {N : Stock J κ} (m : N.Stable) (E : Clauses B.Below (Above q) (Table J κ) I) :
    (Gph (S κ) κ).HS (G:=G) J.Fix (graph table (k.translateRows N E)) := by
  refine graph_HS k covers fixers ?_ ?_
  · intro b r w i h
    exact table_HS covers (k.oldTable N m E h).2
  intro a b r w i h
  exact ⟨_,(k.rows_fixed faith N E a b r w i).mpr h,(table_shift _ _).symm⟩

variable [Action H W]

theorem labels_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (sym : ∀ w, u.HS (G:=G) J.Fix (name w))
    (mov : ∀ a w, name (a • w) = u.shift (k.perm a) (name w))
    (E : Clauses B.Below (Above q) W I) :
    (Gph u κ).HS (G:=G) J.Fix (graph name (Fixing.translateLabels H E)) := by
  refine graph_HS k covers fixers (fun _ _ w _ _ => sym w) ?_
  intro a b r w i h
  exact ⟨_,(Fixing.labels_fixed E a b r w i).mpr h,mov a w⟩

theorem single_HS (covers : ∀ i, ∃ r, J.has r i) (fixers : Exhausts k)
    (E : Clauses B.Below (Above q) I I) :
    (Gph (L κ) κ).HS (G:=G) J.Fix (graph label (Fixing.translateLabels H E)) := by
  apply labels_HS k covers fixers (fun i => label_HS (covers i)) _ E
  intro a i
  rw [k.index,label_shift]

omit [Action H (Above q)] in
theorem single_value (E : Clauses B.Below (Above q) I I) (t : ∃ r, d.seen r) :
    relation F d (graph label E) =
    E.denotation (active B F) (d.above q) (reads F) (reads F) :=
  graph_value label E t (label_eval t)

omit [Action H (Above q)] in
theorem rows_value (E : Clauses B.Below (Above q) (Table J κ) I) (t : ∃ r, d.seen r) :
    relation F d (graph table E) =
    E.denotation (active B F) (d.above q) (value F d) (reads F) :=
  graph_value table E t (table_eval t)
end ProductName
end
end DiagramForcing

#print axioms DiagramForcing.ProductName.graph_HS
#print axioms DiagramForcing.ProductName.rows_HS
#print axioms DiagramForcing.ProductName.single_HS
#print axioms DiagramForcing.ProductName.rows_value
#print axioms DiagramForcing.ProductName.single_value
