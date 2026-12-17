import FJ.SetTheory.PartitionPrinciple.Cardinals.Powers
import FJ.SetTheory.PartitionPrinciple.Cardinals.BlockBounds
import FJ.SetTheory.PartitionPrinciple.Cardinals.Multiplication

/-! Internal coding inequalities for powers in §16. No wellordering of
the power set is used. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {A B H X K L T : V}

theorem powerLe (j : A ≼ B) : power A ≼ power B := by
  obtain ⟨g,_,h⟩ := j
  have d : Fn (fun t => image t (ev g)) := fun t =>
    t.image (f:=fun _ => ev g) (fnEv g Expr.last)
  have k (x : V) (w : x ∈ power A) (i : V) (m : i ∈ A) :
      ev g i ∈ image x (ev g) ↔ i ∈ x := by
    rw [mem_image (fnEv g)]
    constructor
    · rintro ⟨y,u,b⟩
      exact (cancel h m ((power_mem.mp w) _ u) b).symm ▸ u
    exact fun u => ⟨i,u,rfl⟩
  apply embed (f:=fun t => image t (ev g)) d
  · intro x w
    exact power_mem.mpr (subImage (fnEv g) fun _ b =>
      at_val h.toMaps (power_mem.mp w _ b))
  intro x y u v e
  apply Sets.ext
  intro i
  constructor
  · intro z
    have m := power_mem.mp u _ z
    exact (k y v i m).mp (e ▸ (k x u i m).mpr z)
  intro z
  have m := power_mem.mp v _ z
  exact (k x u i m).mp (e.symm ▸ (k y v i m).mpr z)

theorem powerPair (A B : V) : power A ⊗ power B ≼ power (A ⊕ₛ B) := by
  apply embed (f:=fun z => left z ⊕ₛ right z) (fun z => z.left.plus z.right)
  · intro z h
    obtain ⟨x,y,u,v,rfl⟩ := prod_mem.mp h
    simp only [left_pair,right_pair]
    apply power_mem.mpr
    intro w m
    rcases mem_plus.mp m with ⟨i,k,rfl⟩|⟨j,k,rfl⟩
    · exact mem_left.mpr (power_mem.mp u _ k)
    exact mem_right.mpr (power_mem.mp v _ k)
  intro _ _ a b e
  obtain ⟨x,y,_,_,rfl⟩ := prod_mem.mp a
  obtain ⟨o,p,_,_,rfl⟩ := prod_mem.mp b
  simp only [left_pair,right_pair] at e
  apply pair_congr
  · exact Sets.ext fun z => by rw [← mem_left (x:=z) (b:=y),e,mem_left]
  exact Sets.ext fun z => by rw [← mem_right (x:=z) (a:=x),e,mem_right]

theorem powerSquare (d : Doubles A) : power A ⊗ power A ≼ power A :=
  (powerPair _ _).trans (powerLe d)

theorem codeByBits (L : V) {x y : V} (m : x ∈ A) (n : y ∈ A) (p : x ≠ y) :
    power L ≼ functions L A := by
  classical
  let F (u i : V) := if i ∈ u then x else y
  have d (u : V) : Fn (F u) := fun i =>
    Expr.branch (i.mem (.const _)) (.const _) (.const _)
  have t : Fn (fun z => table L (F z)) := fun z =>
    (Expr.const L).image (f:=fun _ i => pair i (F _ i))
      (Expr.last.pair (Expr.branch (Expr.last.mem z.prev) (.const x) (.const y)))
  refine embed t (fun {a} _ => table_mem (d a) (fun i _ => ?_)) ?_
  · unfold F
    split
    · exact m
    exact n
  intro a b j k e
  have eq (i : V) (h : i ∈ L) : F a i = F b i :=
    (ev_table (d a) h).symm.trans ((congrArg (fun g => ev g i) e).trans (ev_table (d b) h))
  apply Sets.ext
  intro i
  constructor
  · intro v
    exact Classical.byContradiction fun w => p (by simpa [F,v,w] using eq i (power_mem.mp j _ v))
  intro v
  exact Classical.byContradiction fun w => p (by simpa [F,v,w] using (eq i (power_mem.mp k _ v)).symm)

theorem flatten (L K : V) : functions L (power K) ≼ power (L ⊗ K) := by
  let C (f : V) := cut (L ⊗ K) (fun z => right z ∈ ev f (left z))
  have d : Fn C := fun u => ((Expr.const L).prod (.const K)).cut
    (p:=fun _ z => right z ∈ ev _ (left z))
    (Expr.last.right.mem (u.prev.ev Expr.last.left))
  have m (f z : V) : z ∈ C f ↔ z ∈ L ⊗ K ∧ right z ∈ ev f (left z) :=
    mem_cut (p:=fun z => right z ∈ ev f (left z)) (fun u => u.right.mem (fnEv f u.left))
  refine embed (f:=C) d (fun {_} _ => power_mem.mpr fun _ w => ((m ..).mp w).1) ?_
  intro f g u v r
  apply fnExt u v
  intro i b
  apply Sets.ext
  intro k
  have e (a : k ∈ K) : k ∈ ev f i ↔ k ∈ ev g i := by
    have t : pair i k ∈ C f ↔ pair i k ∈ C g := by rw [r]
    simpa only [m,product,b,a,true_and,left_pair,right_pair] using t
  exact ⟨fun a => (e (power_mem.mp (at_val (mem_functions.mp u).2 b) k a)).mp a,
    fun a => (e (power_mem.mp (at_val (mem_functions.mp v).2 b) k a)).mpr a⟩

theorem samePower (h : ¬WO A) (i : A ≼ power K) (z : L ⊗ K ≼ L) :
    functions L A ≈ₛ power L := by
  obtain ⟨x,y,u,v,j⟩ := nontrivial h
  exact ⟨(functions_le (J:=L) (I:=L) (by
    obtain ⟨_,l,b,a⟩ := (Same.refl L).bij
    exact ⟨_,l,b.toMaps,a⟩) i).trans ((flatten L K).trans (powerLe z)),
    codeByBits L u v j⟩

theorem powerCopies (t : Basis B H) (i : B ≼ power L) (d : Doubles L)
    (u : Width (power L) T) : power L ≈ₛ T ⊗ B := by
  obtain ⟨_,_,_,p⟩ := t.profile (power L)
  exact ⟨(p.bound t).trans (prodLe (p.width.unique u).fwd (le_refl _)),
    (prodLe u.le i).trans (powerSquare d)⟩

/-- The cardinal arithmetic of Proposition 16.2 with the internal
width of the power set as parameter. -/
theorem oldPower (t : Basis B H) (i : B ≼ power K) (j : K ≼ L)
    (d : Doubles L) (z : L ⊗ K ≼ L) (u : Width (power L) T) :
    functions L H ≈ₛ power L ∧ functions L B ≈ₛ power L ∧ power L ≈ₛ T ⊗ B :=
  ⟨samePower t.nw (t.hb.trans i) z,samePower t.nwB i z,
    powerCopies t (i.trans (powerLe j)) d u⟩

theorem fullPower (t : Basis B H) (i : B ≼ power K) (u : Width (power K) T) :
    power K ≈ₛ B ↔ T ≼ B := by
  refine ⟨fun h => u.le.trans h.fwd,fun h => ⟨?_,i⟩⟩
  obtain ⟨_,_,_,p⟩ := t.profile (power K)
  exact (p.bound t).trans ((prodLe ((p.width.unique u).fwd.trans h) (le_refl _)).trans t.square)

/-- The power-set conclusion for every sufficiently long wellorder.
The last coordinate is the wellordered width of the full power set. -/
structure PowerLaws (B H K : V) : Prop where
  order : WO K
  parents : sub H (power K)
  children : sub B (power K)
  scale : ∀ L, WO L → K ≼ L →
    ∃ T, Width (power L) T ∧ functions L H ≈ₛ power L ∧
      functions L B ≈ₛ power L ∧ power L ≈ₛ T ⊗ B
  criterion : ∀ T, Width (power K) T → (power K ≈ₛ B ↔ T ≼ B)

theorem powerLaws (t : Basis B H) (h : sub H (power K)) (i : sub B (power K))
    (o : WO K) (m : K ⊗ K ≼ K) {x y : V} (u : x ∈ K) (v : y ∈ K) (n : x ≠ y) :
    PowerLaws B H K := by
  refine ⟨o,h,i,?_,fun _ => fullPower t (sub_le i)⟩
  intro L w k
  have d : Doubles K := (double u v n).trans m
  have e := absorbSmaller w o ⟨_,u⟩ d m k
  obtain ⟨T,a⟩ := width t.seed (power L)
  exact ⟨_,a,oldPower t (sub_le i) k ((d.prod L).move ⟨e,coord₁ u⟩) e a⟩

end
end Material.Cardinals
