import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelQuotient
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPP

/-! The five graphs used for a local quotient in the diagram model.
H denotes the parent set, O the children outside a placement, and
w can be any set containing both sorts. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def copies (a b O z : V) := ∃ y, y ∈ O ∧ (z = pair a y ∨ z = pair b y)
def both (H O x : V) := x ∈ H ∨ x ∈ O

def Five (d e H B : V) :=
  (∃ a l, sub d a ∧ OrderOn a l) ∨
  (∃ i j, Injection (rows d e) (el H) i ∧ Injection (el H) (el d) j) ∨
  (∃ O a b i m j, sub O B ∧ a ≠ b ∧
    Injection (rows d e) (both H O) i ∧
    Injection (el H) (el O) m ∧ Injection (copies a b O) (el d) j)

def Alternatives (B H : V) := ∀ d e, sub d B → Partition d e → Five d e H B

variable {B H O w d e a b i m j : V}

theorem two (h : sub H w) (o : sub O w) (disj : ∀ x, x ∈ H → x ∉ O)
    (diff : a ≠ b) (r : Injection (el H) (el O) m)
    (s : Injection (copies a b O) (el d) j) :
    ∃ f, Injection (both H O) (el d) f := by
  let first x z := ∃ y, edge m x y ∧ edge j (pair a y) z
  let P x z := first x z ∨ (x ∈ O ∧ edge j (pair b x) z)
  have defP : Defined₂ P := fun x z => .or
    (.ex (.and (.edge (.param _) x.prev .last)
      (.edge (.param _) (.pair (.param _) .last) z.prev)))
    (.and (.mem x (.param _)) (.edge (.param _) (.pair (.param _) x) z))
  have bounds : ∀ x z, P x z → both H O x ∧ z ∈ d := by
    rintro x z (⟨_,u,v⟩|⟨u,v⟩)
    · exact ⟨.inl (r.src u),s.dst v⟩
    exact ⟨.inr u,s.dst v⟩
  obtain ⟨f,_,k⟩ := graph w d defP (fun x z m =>
    ⟨(bounds _ _ m).1.elim (h x) (o x),(bounds _ _ m).2⟩)
  refine ⟨f,⟨⟨?_,fun _ _ e => (bounds _ _ ((k ..).mp e)).2,?_⟩,?_⟩⟩
  · intro x
    constructor
    · rintro (c|c)
      · obtain ⟨y,u⟩ := r.apply c
        obtain ⟨z,v⟩ := s.apply (x:=pair a y) ⟨y,r.dst u,.inl rfl⟩
        exact ⟨z,(k ..).mpr (.inl ⟨_,u,v⟩)⟩
      obtain ⟨z,v⟩ := s.apply (x:=pair b x) ⟨x,c,.inr rfl⟩
      exact ⟨z,(k ..).mpr (.inr ⟨c,v⟩)⟩
    rintro ⟨_,q⟩
    exact (bounds _ _ ((k ..).mp q)).1
  · intro x z z' q q'
    rcases (k ..).mp q with ⟨_,u,v⟩|⟨u,v⟩ <;>
      rcases (k ..).mp q' with ⟨_,g,t⟩|⟨g,t⟩
    · cases r.val u g
      exact s.val v t
    · exact False.elim (disj _ (r.src u) g)
    · exact False.elim (disj _ (r.src g) u)
    exact s.val v t
  intro x y z q q'
  rcases (k ..).mp q with ⟨_,u,v⟩|⟨u,v⟩ <;>
    rcases (k ..).mp q' with ⟨_,g,t⟩|⟨g,t⟩
  · cases (pair_eq (s.inj v t)).2
    exact r.inj u g
  · exact False.elim (diff (pair_eq (s.inj v t)).1)
  · exact False.elim (diff (pair_eq (s.inj t v)).1)
  exact (pair_eq (s.inj v t)).2

theorem Alternatives.localCodes (hy : Alternatives B H)
    (h : sub H w) (u : sub B w) (disj : ∀ x, x ∈ H → x ∉ B) : Local B := by
  intro d e b p
  rcases hy d e b p with ⟨a,l,t,o⟩|⟨i,j,r,s⟩|⟨O,a,c,i,m,j,t,n,r,v,s⟩
  · exact p.ordered t o
  · obtain ⟨_,_,f⟩ := r.compose s (a:=power d) (b:=d)
      (fun _ z => p.typed z) (fun _ z => z)
    exact p.byRows f
  obtain ⟨_,k⟩ := two h (fun _ z => u _ (t _ z)) (fun _ z y => disj _ z (t _ y)) n v s
  obtain ⟨_,_,f⟩ := r.compose k (a:=power d) (b:=d)
    (fun _ z => p.typed z) (fun _ z => z)
  exact p.byRows f

end Material
#print axioms Material.Alternatives.localCodes
