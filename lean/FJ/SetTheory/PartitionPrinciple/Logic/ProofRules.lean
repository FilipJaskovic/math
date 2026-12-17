import FJ.SetTheory.PartitionPrinciple.Logic.ProofSyntax

/-! Classical first-order natural deduction with equality, in a
language without function or constant symbols. Under an extra variable
all old assumptions are weakened, including in existential elimination. -/
namespace ChoiceProofs.Logic

abbrev Theory := Sentence → Prop

/-- T is the theory of closed axioms, Γ the list of temporary assumptions.
The rule nonempty lets one use a fresh variable even in a closed proof. -/
inductive Derives (T : Theory) : {k : Nat} → List (Formula k) → Formula k → Prop where
  | theory {s : Sentence} : T s → Derives T [] s
  | hyp {n : Nat} {Γ : List (Formula n)} {p : Formula n} : p ∈ Γ → Derives T Γ p
  | weaken {n : Nat} {Γ Δ : List (Formula n)} {p : Formula n} :
      Γ ⊆ Δ → Derives T Γ p → Derives T Δ p
  | rename {n m : Nat} {Γ : List (Formula n)} {p : Formula n}
      (f : Fin n → Fin m) : Derives T Γ p →
      Derives T (Γ.map (Formula.rename f)) (p.rename f)
  | nonempty {n : Nat} {Γ : List (Formula n)} {p : Formula n} :
      Derives T (Γ.map Formula.weaken) p.weaken → Derives T Γ p
  | cut {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ p → Derives T (p :: Γ) q → Derives T Γ q
  | andI {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ p → Derives T Γ q → Derives T Γ (p.and q)
  | andL {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ (p.and q) → Derives T Γ p
  | andR {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T Γ (p.and q) → Derives T Γ q
  | negI {n : Nat} {Γ : List (Formula n)} {p q : Formula n} :
      Derives T (p :: Γ) q → Derives T (p :: Γ) q.neg → Derives T Γ p.neg
  | absurd {n : Nat} {Γ : List (Formula n)} {p q r : Formula n} :
      Derives T Γ p → Derives T Γ p.neg → Derives T Γ r
  | classical {n : Nat} {Γ : List (Formula n)} {p : Formula n} :
      Derives T Γ p.neg.neg → Derives T Γ p
  | exI {n : Nat} {Γ : List (Formula n)} {a : Formula (n+1)}
      (i : Fin n) : Derives T Γ (a.atVar i) → Derives T Γ a.ex
  | exE {n : Nat} {Γ : List (Formula n)} {p : Formula n} {a : Formula (n+1)} :
      Derives T Γ a.ex → Derives T (a :: Γ.map Formula.weaken) p.weaken →
      Derives T Γ p
  | refl {n : Nat} {Γ : List (Formula n)}
      (i : Fin n) : Derives T Γ (.eq i i)
  | subst {n : Nat} {Γ : List (Formula n)} {i j : Fin n}
      (a : Formula (n+1)) : Derives T Γ (.eq i j) → Derives T Γ (a.atVar i) →
      Derives T Γ (a.atVar j)

variable {n : Nat} {Γ : List (Formula n)} {p : Formula n} {s : Sentence}

def Proves (T : Theory) (s : Sentence) := Derives T [] s

def Consistent (T : Theory) := ¬∃ s, Proves T s ∧ Proves T s.neg

def models (E : Relation) (T : Theory) := ∀ s, T s → trueIn E s

def accepts (E : Relation) (v : Fin n → Nat) (Γ : List (Formula n)) :=
  ∀ p, p ∈ Γ → holds E p v

variable {T : Theory} {E : Relation} {v : Fin n → Nat}

theorem accepts.cons (h : accepts E v Γ) (a : holds E p v) : accepts E v (p :: Γ) := by
  intro q u
  rcases List.mem_cons.mp u with rfl|b
  · exact a
  exact h q b

theorem accepts.fresh (h : accepts E v Γ) (x : Nat) :
    accepts E (extend v x) (Γ.map Formula.weaken) := by
  intro q u
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp u
  exact (holds_weaken b x).mpr (h b k)

theorem sound (h : models E T) (d : Derives T Γ p) :
    ∀ v, accepts E v Γ → holds E p v := by
  induction d with
  | theory t =>
    intro v _
    have l : v = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [l]
    exact h _ t
  | hyp a => exact fun _ e => e _ a
  | weaken b _ u => exact fun _ e => u _ fun q s => e q (b s)
  | rename f _ u =>
    intro v e
    apply (holds_rename _ f _).mpr
    exact u _ fun q a => (holds_rename q f _).mp (e _ (List.mem_map.mpr ⟨q,a,rfl⟩))
  | nonempty _ u => exact fun _ e => (holds_weaken _ 0).mp (u _ (e.fresh 0))
  | cut _ _ u w => exact fun _ e => w _ (e.cons (u _ e))
  | andI _ _ u w => exact fun _ e => ⟨u _ e,w _ e⟩
  | andL _ u => exact fun _ e => (u _ e).1
  | andR _ u => exact fun _ e => (u _ e).2
  | negI _ _ u w => exact fun _ e t => w _ (e.cons t) (u _ (e.cons t))
  | absurd _ _ u w => exact fun _ e => (w _ e (u _ e)).elim
  | classical _ u => exact fun _ e => Classical.byContradiction (u _ e)
  | exI i _ u => exact fun v e => ⟨v i,(holds_atVar _ _).mp (u _ e)⟩
  | exE _ _ u w =>
    intro v e
    obtain ⟨x,k⟩ := u v e
    exact (holds_weaken _ x).mp (w _ ((e.fresh x).cons k))
  | refl => exact fun _ _ => rfl
  | subst a _ _ u w =>
    intro v e
    apply (holds_atVar a _).mpr
    have b := (holds_atVar a _).mp (w v e)
    exact (show v _ = v _ from u v e) ▸ b

theorem sentenceSound (h : models E T) (d : Proves T s) : trueIn E s :=
  sound h d _ (fun _ t => by cases t)

theorem consistent_of_model (h : models E T) : Consistent T :=
  fun ⟨_,d,e⟩ => sentenceSound h e (sentenceSound h d)

end ChoiceProofs.Logic

#print axioms ChoiceProofs.Logic.sound

