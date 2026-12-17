import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelBijection

/-! Set-indexed families, tagged sums and the statement FB.
The input is a single parent relation. The two families and their
totals are built inside V by Separation. -/
namespace Material
universe u
variable {V : Type u} [Language V] [Sets V]
open Language Sets

def indexed (I f : V) := ∃ b, sub f (prod I b) ∧ Maps (el I) (el b) f

def sumOf (I f X : V) := ∀ z, z ∈ X ↔
  ∃ i t b, i ∈ I ∧ edge f i t ∧ b ∈ t ∧ z = pair i b

def FB (V : Type u) [Language V] [Sets V] :=
  ∀ I f g X Y : V, indexed I f → indexed I g →
    (∀ i t u, edge f i t → edge g i u → bijects t u) →
    sumOf I f X → sumOf I g Y → bijects X Y

def children (r i t : V) := ∀ z, z ∈ t ↔ edge r z i
def tagged (H r z : V) := ∃ i b, i ∈ H ∧ edge r b i ∧ z = pair i b

variable {B H r f g : V}

theorem family (m : Maps (el B) (el H) r) :
    ∃ f, indexed H f ∧ ∀ i t, edge f i t ↔ i ∈ H ∧ children r i t := by
  have d : Defined₂ (children r) := fun i t =>
    .all (.iff (.mem .last t.prev) (.edge (.param _) .last i.prev))
  obtain ⟨f,c,v⟩ := formTable H (power B) d
  have q : ∀ i t, edge f i t ↔ i ∈ H ∧ children r i t := by
    intro i t
    rw [v]
    exact ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ =>
      ⟨k,power_mem.mpr (fun z a => m.src ((h z).mp a)),h⟩⟩
  refine ⟨f,⟨_,c,⟨?_,fun _ _ e => ((v ..).mp e).2.1,?_⟩⟩,q⟩
  · intro i
    constructor
    · intro h
      obtain ⟨t,k⟩ := formSet B (p:=fun z => edge r z i)
        (fun z => .edge (.param _) z (.param _))
      exact ⟨t,(q ..).mpr ⟨h,fun z => (k z).trans ⟨And.right,fun a => ⟨m.src a,a⟩⟩⟩⟩
    rintro ⟨_,e⟩
    exact ((q ..).mp e).1
  intro _ _ _ a b
  exact Sets.ext fun z =>
    (((q ..).mp a).2 z).trans (((q ..).mp b).2 z).symm

theorem constant (H : V) : ∃ g, indexed H g ∧ ∀ i t, edge g i t ↔ i ∈ H ∧ t = H := by
  have d : Defined₂ (fun i t => i ∈ H ∧ t = H) :=
    fun i t => .and (.mem i (.param _)) (.eq t (.param _))
  obtain ⟨g,c,v⟩ := graph H (power H) (p:=fun i t => i ∈ H ∧ t = H) d (by
    rintro _ _ ⟨m,rfl⟩
    exact ⟨m,power_mem.mpr (fun _ e => e)⟩)
  refine ⟨g,⟨_,c,⟨?_,fun _ _ e => (product.mp (c _ e)).2,?_⟩⟩,v⟩
  · intro i
    exact ⟨fun m => ⟨H,(v ..).mpr ⟨m,rfl⟩⟩,fun ⟨_,e⟩ => ((v ..).mp e).1⟩
  exact fun _ _ _ a b => ((v ..).mp a).2.trans ((v ..).mp b).2.symm

theorem total (m : Maps (el B) (el H) r) (h : indexed H f)
    (v : ∀ i t, edge f i t ↔ i ∈ H ∧ children r i t) :
    ∃ X, sumOf H f X ∧ el X = tagged H r := by
  obtain ⟨_,_,n⟩ := h
  obtain ⟨X,c,k⟩ := formTable H B (p:=fun i b => edge r b i)
    (fun i b => .edge (.param _) b i)
  have eq : ∀ z, z ∈ X ↔ tagged H r z := by
    intro z
    constructor
    · intro p
      obtain ⟨i,b,f,_,rfl⟩ := prod_mem.mp (c _ p)
      exact ⟨i,b,f,((k ..).mp p).2.2,rfl⟩
    rintro ⟨i,b,l,e,rfl⟩
    exact (k ..).mpr ⟨l,m.src e,e⟩
  refine ⟨X,?_,funext (fun z => propext (eq z))⟩
  intro z
  rw [eq]
  constructor
  · rintro ⟨i,b,l,e,rfl⟩
    obtain ⟨t,u⟩ := n.apply l
    exact ⟨i,t,b,l,u,(((v ..).mp u).2 b).mpr e,rfl⟩
  rintro ⟨i,t,b,l,u,e,rfl⟩
  exact ⟨i,b,l,(((v ..).mp u).2 b).mp e,rfl⟩

theorem square (v : ∀ i t, edge g i t ↔ i ∈ H ∧ t = H) :
    sumOf H g (prod H H) := by
  intro z
  rw [prod_mem]
  constructor
  · rintro ⟨i,b,l,m,rfl⟩
    exact ⟨i,H,b,l,(v ..).mpr ⟨l,rfl⟩,m,rfl⟩
  rintro ⟨i,t,b,l,u,e,rfl⟩
  cases ((v ..).mp u).2
  exact ⟨i,b,l,e,rfl⟩

end Material
#print axioms Material.total
#print axioms Material.family
