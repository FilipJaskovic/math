import FJ.SetTheory.PartitionPrinciple.Diagrams.Suffixes.Operations

/-! Fix a set of selected operations closed under the parameter
lists. Insert all earlier operations up to a variable cut in the
original order. The two submonoids just before and after each cut
have the right-factor property in the final monoid. -/
namespace HorizontalSuffix
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open Monoid (assoc oneMul mulOne cancel leIff)
noncomputable section

variable {T U V : Type 1} [Monoid T] [Monoid U] [Monoid V]

variable {I : Type 1} [Order I]


namespace Operations
variable (O : Operations I T) {s t J : I → Prop} {i j b : I} {x y : T}


def lower (J : I → Prop) (b : I) := fun j => J j ∨ lt j b
def upper (J : I → Prop) (b : I) := fun j => J j ∨ j ≤ b
def contains (J : I → Prop) := ∀ i j, J i → O.deps i j → J j

theorem nested (j : I) (a : lower J b j) : upper J b j :=
  a.imp_right And.left

theorem lowCut (n : ¬J b) : upto (lower J b) b = (fun j => lt j b) := by
  funext j
  apply propext
  constructor
  · rintro ⟨p,k⟩
    exact ⟨k,by rintro rfl; exact p.elim n (fun t => t.2 rfl)⟩
  exact fun k => ⟨Or.inr k,k.1⟩

theorem highCut (a : J b) : upto (lower J b) b = (fun j => j ≤ b) := by
  funext j
  refine propext ⟨And.right,?_⟩
  intro k
  by_cases e : j = b
  · subst j; exact ⟨Or.inl a,k⟩
  exact ⟨Or.inr ⟨k,e⟩,k⟩

theorem atCut (J : I → Prop) (b : I) : upto (upper J b) b = (fun j => j ≤ b) :=
  funext fun _ => propext ⟨And.right,fun k => ⟨Or.inr k,k⟩⟩

theorem restrict (s : I → Prop) (a : lt j i) :
    upto (below s i) j = upto s j :=
  funext fun _ => propext ⟨fun ⟨h,k⟩ => ⟨h.1,k⟩,fun ⟨h,k⟩ => ⟨⟨h,ltSide k a⟩,k⟩⟩

theorem pairAt (h : O.Sound) (d : O.contains J) (b i : I)
    (p : upper J b i) (e : b ≤ i) :
    Pair (O.group (upto (lower J b) i)) (O.group (upto (upper J b) i)) := by
  induction i using O.founded.induction with
  | h i ih =>
    by_cases m : b = i
    · subst i
      rw [atCut]
      by_cases n : J b
      · rw [highCut n]; exact O.thruClosed h b
      rw [lowCut n]; exact h.birth b
    have r : lt b i := ⟨e,m⟩
    have v : J i := p.resolve_right fun l => m (Order.antisymm e l)
    have l : lower J b i := Or.inl v
    rw [O.cutStep l,O.cutStep p]
    apply h.extend
    · apply O.cutPair (i:=b) ⟨Or.inr Order.rfl,r⟩ (fun j g => ⟨nested _ g.1,g.2⟩)
      intro j y bj
      rw [restrict _ y.2,restrict _ y.2]
      exact ih j y.2 y.1 bj
    · exact O.monotone (fun _ z => z.2)
    refine ⟨O.leaf _,?_⟩
    intro j a x k
    exact O.generator (s:=below (lower J b) i) ⟨Or.inl (d i j v a),O.prior a⟩ k

theorem adjacent (h : O.Sound) (d : O.contains J) (b : I) :
    Pair (O.group (lower J b)) (O.group (upper J b)) :=
  O.cutPair (i:=b) (Or.inr Order.rfl) nested (O.pairAt h d b)


theorem chooseIndex (a : (O.group s).mem x) (n : ¬(O.group J).mem x) :
    ∃ i, s i ∧ ¬J i := by
  apply Classical.byContradiction
  intro k
  exact n (O.monotone (fun j p => Classical.byContradiction (fun t => k ⟨j,p,t⟩)) a)

theorem lowers {i j : I} (a : i ≤ j) :
    (O.group (lower J i)).sub (O.group (lower J j)) :=
  O.monotone (fun _ h => h.imp_right (fun b => ltDown b a))

/-- Strict inclusion thresholds give a well-founded comparison
without selecting ranks in the order of operations. -/
def earlier (J : I → Prop) (x y : T) :=
  ∃ i, (O.group (lower J i)).mem x ∧ ¬(O.group (lower J i)).mem y

theorem earlierWF (J : I → Prop) : WellFounded (O.earlier J) := by
  have r : ∀ i x, (O.group (lower J i)).mem x → Acc (O.earlier J) x := by
    intro i
    induction i using O.founded.induction with
    | h i ih =>
      intro x p
      constructor
      rintro y ⟨j,a,b⟩
      have n : ¬i ≤ j := fun k => b (O.lowers k p)
      exact ih j ⟨(O.line i j).resolve_left n,by rintro rfl; exact n Order.rfl⟩ y a
  refine ⟨fun x => Acc.intro x ?_⟩
  rintro y ⟨j,a,_⟩
  exact r j y a

theorem cutCore (a : (O.group (lower J i)).mem x) (b : lt j i) :
    ∃ k, lt k i ∧ j ≤ k ∧ (O.group (upper J k)).mem x := by
  change Part.Words _ _ at a
  induction a generalizing j with
  | one => exact ⟨_,b,Order.rfl,(O.group _).unit⟩
  | letter h =>
    rcases h with rfl|⟨r,p,v⟩
    · exact ⟨_,b,Order.rfl,O.leaf _⟩
    rcases p with p|p
    · exact ⟨_,b,Order.rfl,O.generator (s:=upper J j) (Or.inl p) v⟩
    rcases O.line j r with k|k
    · exact ⟨_,p,k,O.generator (s:=upper J r) (Or.inr Order.rfl) v⟩
    exact ⟨_,b,Order.rfl,O.generator (s:=upper J j) (Or.inr k) v⟩
  | product _ _ f g =>
    obtain ⟨r,m,u,v⟩ := f b
    obtain ⟨k,n,w,p⟩ := g m
    exact ⟨_,n,trans u w,(O.group _).mul
      (O.monotone (fun _ h => h.imp_right (fun l => trans l w)) v) p⟩

theorem first (h : O.Sound) (n : ¬(O.group J).mem x) :
    ∃ i, (O.group (upper J i)).mem x ∧ ¬(O.group (lower J i)).mem x := by
  suffices ∀ i, (O.group (upper J i)).mem x →
      ∃ i, (O.group (upper J i)).mem x ∧ ¬(O.group (lower J i)).mem x by
    obtain ⟨i,t,_⟩ := O.chooseIndex (h.covers x) n
    obtain ⟨j,_,_,r⟩ := O.cut (i:=i) _ (h.covers x) (fun _ => id) t
    exact this j (O.monotone (fun _ k => Or.inr k.2) r)
  intro i
  induction i using O.founded.induction with
  | h i ih =>
    intro p
    by_cases b : (O.group (lower J i)).mem x
    · obtain ⟨j,q,t⟩ := O.chooseIndex b n
      obtain ⟨k,u,_,r⟩ := O.cutCore b (q.resolve_left t)
      exact ih k u r
    exact ⟨_,p,b⟩

theorem drop (h : O.Sound) (c : O.contains J) (n : ¬(O.group J).mem x)
    {u d : T} (a : (O.group J).mem u) (v : (O.group J).mem d)
    (p : x ≤ u) (q : u ≤ x*d) : O.earlier J (x*d) x := by
  obtain ⟨i,s,t⟩ := O.first h n
  have k := O.adjacent h c i
  have sub : (O.group J).sub (O.group (lower J i)) := O.monotone (fun _ => Or.inl)
  obtain ⟨z,rfl⟩ := leIff.mp p
  obtain ⟨w,e⟩ := leIff.mp q
  have b := k.right s (sub a)
  have l : d = z*w := cancel (e.trans (assoc _ _ _))
  rw [l] at v
  have f := k.right (k.incl b) (sub v)
  exact ⟨i,e.symm ▸ (O.group _).mul (sub a) f,t⟩

end Operations
end
end HorizontalSuffix
#print axioms HorizontalSuffix.Operations.earlierWF
#print axioms HorizontalSuffix.Operations.drop
