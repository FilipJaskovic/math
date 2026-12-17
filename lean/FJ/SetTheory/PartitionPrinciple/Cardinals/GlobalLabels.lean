import FJ.SetTheory.PartitionPrinciple.Cardinals.RowLabels

/-! Pass from the seed to arbitrary families. Split the index set and
the union into wellordered lists of slices. Only the pair of slice
coordinates is used to index the choices of labeling functions. -/
namespace Material.Cardinals
open Language Sets
noncomputable section
universe u
variable {V : Type u} [Language V] [Sets V] [Base V]


variable {B C T U W I f g : V} {F : V → V}

def window (B C a i : V) := cut B fun x =>
  pair (pair (left a) i) (pair (right a) x) ∈ C

omit [Sets V] in
theorem fnWindow (B C : V) : Fn₂ (window B C) := by
  intro Γ ρ x y a b
  exact (Expr.const B).cut (p:=fun s z =>
    pair (pair (left (x s)) (y s)) (pair (right (x s)) z) ∈ C)
    (((a.prev.left.pair b.prev).pair (a.prev.right.pair .last)).mem (.const C))

omit [Sets V] in
theorem memWindow {a i x : V} :
    x ∈ window B C a i ↔ x ∈ B ∧ pair (pair (left a) i) (pair (right a) x) ∈ C :=
  mem_cut (p:=fun z => pair (pair (left a) i) (pair (right a) z) ∈ C)
    fun x => ((Expr.const _).pair ((Expr.const _).pair x)).mem (.const _)

omit [Sets V] in
theorem testWindow (B C W : V) :
    Pred₂ (fun a g => Labels B (window B C a) W (ev g)) := by
  intro Γ ρ x y a b
  exact .all (.imp (Expr.last.mem (.const B)) (.all (.imp
    (Expr.last.mem (fnWindow B C a.prev.prev Expr.last.prev)) (.and
      ((b.prev.prev.ev (Expr.last.prev.pair .last)).mem (.const W))
      (.all (.imp (Expr.last.mem (fnWindow B C a.prev.prev.prev Expr.last.prev.prev))
        (.imp ((b.prev.prev.prev.ev (Expr.last.prev.prev.pair Expr.last.prev)).eq
          (b.prev.prev.prev.ev (Expr.last.prev.prev.pair .last))) (Expr.last.prev.eq .last))))))))

def rect (f g z : V) := pair (ev f (left z)) (ev g (right z))

omit [Sets V] in
theorem fnRect (f g : V) : Fn (rect f g) := fun z =>
  (fnEv f z.left).pair (fnEv g z.right)

omit [Sets V] in
@[simp] theorem rectPair (f g i x : V) :
    rect f g (pair i x) = pair (ev f i) (ev g x) := by simp [rect]

theorem rectLabel {s : V} (d : Fn F) {i : V} (m : i ∈ I) (v : ev f i = s) {z : V}
    (t : Injection (el I) (el (T ⊗ B)) f) :
    pair s z ∈ image (total I F) (rect f g) ↔ ∃ x, x ∈ F i ∧ z = ev g x := by
  subst s
  rw [mem_image (fnRect f g)]
  constructor
  · rintro ⟨y,u,o⟩
    obtain ⟨j,x,b,c,rfl⟩ := (mem_total d).mp u
    rw [rectPair] at o
    obtain ⟨p,q⟩ := pair_eq o
    exact ⟨x,cancel t m b p ▸ c,q⟩
  rintro ⟨x,c,rfl⟩
  exact ⟨_,(tag d).mpr ⟨m,c⟩,(rectPair f g i x).symm⟩

theorem windowsWO (d : Fn F) (o : ∀ i, i ∈ I → WO (F i))
    (t : Injection (el I) (el (T ⊗ B)) f) (g a j : V) :
    WO (window B (image (total I F) (rect f g)) a j) := by
  let X := window B (image (total I F) (rect f g)) a j
  by_cases k : Inh X
  · obtain ⟨y,b⟩ := k
    obtain ⟨r,p,q⟩ := (mem_image (fnRect f g)).mp (memWindow.mp b).2
    obtain ⟨i,x,m,_,rfl⟩ := (mem_total d).mp p
    rw [rectPair] at q
    have v := (pair_eq q).1.symm
    apply ((o i m).image (F:=fun x => right (ev g x)) (fun x => (fnEv g x).right)).subset
    intro z e
    obtain ⟨x,c,w⟩ := (rectLabel d m v t).mp (memWindow.mp e).2
    exact (mem_image (f:=fun x => right (ev g x)) (fun x => (fnEv g x).right)).mpr
      ⟨x,c,by rw [← w,right_pair]⟩
  exact wo_nil.subset (fun y b => (k ⟨y,b⟩).elim)

def readWindows (f g h z : V) :=
  pair (left (ev g (right z))) (ev (ev h (pair (left (ev f (left z)))
    (left (ev g (right z))))) (pair (right (ev f (left z))) (right (ev g (right z)))))

omit [Sets V] in
theorem fnReadWindows (f g h : V) : Fn (readWindows f g h) := fun z =>
  (fnEv g z.right).left.pair ((fnEv h ((fnEv f z.left).left.pair
    (fnEv g z.right).left)).ev ((fnEv f z.left).right.pair (fnEv g z.right).right))

theorem transferWindows (d : Fn F) (t : Injection (el I) (el (T ⊗ B)) f)
    (u : Injection (el (un (image I F))) (el (U ⊗ B)) g)
    {h : V} (k : ∀ a, a ∈ T ⊗ U →
      Labels B (window B (image (total I F) (rect f g)) a) W (ev (ev h a))) :
    Labels I F (U ⊗ W) (readWindows f g h) := by
  intro i m x b
  obtain ⟨a,j,p,q,y⟩ := prod_mem.mp (at_val t.toMaps m)
  have live (x : V) (b : x ∈ F i) : x ∈ un (image I F) :=
    mem_un.mpr ⟨_,(mem_image d).mpr ⟨i,m,rfl⟩,b⟩
  obtain ⟨c,z,e,l,n⟩ := prod_mem.mp (at_val u.toMaps (live x b))
  have inside (x z : V) (b : x ∈ F i) (l : z ∈ B) (n : ev g x = pair c z) :
      z ∈ window B (image (total I F) (rect f g)) (pair a c) j := by
    rw [memWindow,left_pair,right_pair]
    exact ⟨l,(rectLabel d m y t).mpr ⟨_,b,n.symm⟩⟩
  have lab := k _ (product.mpr ⟨p,e⟩) j q z (inside x z b l n)
  simp only [readWindows,left_pair,right_pair,y,n]
  refine ⟨product.mpr ⟨e,lab.1⟩,?_⟩
  intro w r
  obtain ⟨c',z',_,s,w'⟩ := prod_mem.mp (at_val u.toMaps (live w r))
  simp only [w',left_pair,right_pair]
  intro eq
  obtain ⟨rfl,eq⟩ := pair_eq eq
  have ez := lab.2 _ (inside w z' r s w') eq
  exact cancel u (live x b) (live w r) (by rw [n,w',ez])

theorem LocalLabels.global (l : LocalLabels B W) (o : WO W) (pp : PP V) (s : Seed B)
    (d : Fn F) (w : ∀ i, i ∈ I → WO (F i)) :
    ∃ U h, WO U ∧ Labels I F U (ev h) := by
  obtain ⟨T,a,f,_,t⟩ := seedBound pp s I
  obtain ⟨U,b,g,_,u⟩ := seedBound pp s (un (image I F))
  let C := image (total I F) (rect f g)
  obtain ⟨h,k⟩ := (a.prod b).choose s.choiceWO (testWindow B C W)
    (fun z _ => l _ (fun i => fnWindow B C (.const z) i)
      fun i _ => ⟨fun _ n => (memWindow.mp n).1,windowsWO d w t g z i⟩)
  obtain ⟨h',r⟩ := (transferWindows d t u k).internal d (fnReadWindows f g h)
  exact ⟨_,h',b.prod o,r⟩

end
end Material.Cardinals
