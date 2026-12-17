import FJ.SetTheory.PartitionPrinciple.Cardinals.PowerBounds

/-! An internal map into a power set can be read as a single incidence
relation. Injectivity means that any two rows differ at a column. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]

def Distinguishes (A L r : V) :=
  ∀ i j, i ∈ A → j ∈ A → (∀ k, k ∈ L → (edge r i k ↔ edge r j k)) → i = j

theorem powerRows (A L : V) : A ≼ power L ↔ ∃ r, Distinguishes A L r := by
  constructor
  · rintro ⟨f,_,h⟩
    obtain ⟨r,_,s⟩ := formTable A L (p:=fun i k => k ∈ ev f i)
      (fun i k => (Expr.term k).mem (fnEv f (.term i)))
    refine ⟨r,fun i j a b e => cancel h a b ?_⟩
    apply Sets.ext
    intro k
    constructor
    · intro v
      have z := power_mem.mp (at_val h.toMaps a) k v
      exact ((s ..).mp ((e k z).mp ((s ..).mpr ⟨a,z,v⟩))).2.2
    intro v
    have z := power_mem.mp (at_val h.toMaps b) k v
    exact ((s ..).mp ((e k z).mpr ((s ..).mpr ⟨b,z,v⟩))).2.2
  rintro ⟨r,t⟩
  let f i := cut L (fun k => edge r i k)
  have d : Fn f := fun i => (Expr.const L).cut
    (p:=fun _ k => edge r _ k) ((Expr.const r).edge i.prev Expr.last)
  have m (i k : V) : k ∈ f i ↔ k ∈ L ∧ edge r i k :=
    mem_cut (p:=fun k => edge r i k) (fun v => (Expr.const r).edge (.const i) v)
  apply embed (f:=f) d (fun _ => power_mem.mpr (fun _ b => ((m ..).mp b).1))
  intro i j a b e
  apply t i j a b
  intro k u
  have w : k ∈ f i ↔ k ∈ f j := by rw [e]
  simpa only [m,u,true_and] using w

end
end Material.Cardinals
