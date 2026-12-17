import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.MatrixList

/-! For each prescribed Collection matrix the ground only needs
to bound names witnessing that matrix, one at each admitting
branch and mark. The formula contains no name constants. -/
namespace SymmetricTree
open Tree Name
noncomputable section
variable {C : Type 1}
namespace Shelf
variable {S : Shelf C} {on : C → Prop}

open DiagramForcing LocalClasses
open LiftedProbe (Order)
variable {P ι α : Type 1} [Order P] {R : Basis P C} {d : Cone P} {m : P → C}
  {s : ι → Option C} {x : ι → Name C} {t : α → Option C} {y : α → Name C}

variable {n : Nat}
open Material (Matrix)
variable {L : List Material.Task}

def query (S : Shelf C) : {n : Nat} → Matrix n → Ask S n
  | _,.mem i j => .mem (.var i) (.var j)
  | _,.eq i j => .eq (.var i) (.var j)
  | _,.both f g => .both (query S f) (query S g)
  | _,.neg f => .neg (query S f)
  | _,.ex f => .ex (query S f)

theorem queryEval (f : Matrix n) (v : Fin n → S.World on) :
    (S.query f).holds v ↔ f.eval v := by
  induction f with
  | mem i j => rfl
  | eq i j => rfl
  | both f g h k => exact and_congr (h v) (k v)
  | neg f h => exact not_congr (h v)
  | ex f h => exact exists_congr fun x => h (push v x)

def request (R : Basis P C) (f : Material.Task) (v : Fin f.arity → S.Old)
    (x y : S.Old) (p : P) :=
  (S.query f.matrix).force R (push (push v x) y) p

theorem answers (a : Observed S R m d on) (z : Ask.decided S R d)
    (f : Material.Task) (v : Fin f.arity → S.Old) (u w : S.Old) :
    (∃ p, d.seen p ∧ request R f v u w p) ↔
      f.instanceOf (env on v) (interpret on u) (interpret on w) := by
  unfold request Material.Task.instanceOf
  rw [Ask.truth a z,queryEval,env_push,env_push]

def Provides (S : Shelf C) (R : Basis P C) (L : List Material.Task) :=
  ∀ {ι : Type 1} {s : ι → Option C} {x : ι → Name C}
    (h : S.old (node ι s x)) (f : Material.Task), f ∈ L → ∀ v : Fin f.arity → S.Old,
      ∃ (J : Type 1) (u : J → S.Old), S.old (Name.all (fun j => (u j).val)) ∧
      ∀ (i : ι) (p : P), (∃ y, request R f v ⟨x i,S.below h i⟩ y p) →
        ∃ j, request R f v ⟨x i,S.below h i⟩ (u j) p

theorem fromName (a : S.World on) : ∃ x : S.Old, interpret on x = a := by
  induction a using byName with | m t h => exact ⟨⟨t,h⟩,rfl⟩

theorem realizeParameters (v : Fin n → S.World on) : ∃ w, env on w = v := by
  let w := fun i => Classical.choose (fromName (v i))
  exact ⟨w,funext fun i => Classical.choose_spec (fromName (v i))⟩


theorem instanceCollection (a : Observed S R m d on) (z : Ask.decided S R d)
    (k : S.Provides R L) (f : Material.Task) (r : f ∈ L) :
    f.collection (S.World on) := by
  intro v w
  obtain ⟨t,rfl⟩ := realizeParameters v
  induction w using byName with | m u h =>
  cases u with | node ι s x =>
  obtain ⟨J,y,l,b⟩ := k h f r t
  refine ⟨obj on l,?_⟩
  rintro q g ⟨c,e⟩
  obtain ⟨i,_,rfl⟩ := (entry h).mp g
  obtain ⟨u,rfl⟩ := fromName c
  let o : S.Old := ⟨x i,S.below h i⟩
  obtain ⟨p,sp,gp⟩ := (answers a z f t o u).mpr e
  obtain ⟨j,wj⟩ := b i p ⟨u,gp⟩
  exact ⟨interpret on (y j),(entry l).mpr ⟨j,trivial,rfl⟩,
    (answers a z f t o (y j)).mp ⟨p,sp,wj⟩⟩

structure Enough (S : Shelf C) (R : Basis P C) (m : P → C) (L : List Material.Task) :
    Prop extends S.Closed R m where
  grand : S.Grand
  witnesses : S.Provides R L
  count : S.old (constant omega)

theorem fragment (k : S.Enough R m L) (a : S.Observed R m d on) (e : Ask.decided S R d) :
    Material.Fragment L (S.World on) := by
  obtain ⟨_,⟨z,_,empty⟩,_⟩ := infinite on k.count
  have u : Material.Separates (S.World on) := separate a e k.selects
  have v := instanceCollection a e k.witnesses
  exact ⟨ext,⟨z,empty⟩,fun x y => ⟨two x y,hasTwo x y⟩,union k.grand u,
    power a k.powers,infinite on k.count,regular _ _,u,v,
    fun f h => Material.Task.replace u (v f h)⟩

end Shelf
end
end SymmetricTree

#print axioms SymmetricTree.Shelf.fragment
