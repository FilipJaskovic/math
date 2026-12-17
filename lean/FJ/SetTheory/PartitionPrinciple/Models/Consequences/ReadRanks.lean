import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.FixedRanks
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.RowCodes

/-! A single table in the selected model names every label over each
index. On the labels present whenever the index is present, a digit
can name at most one label. -/
namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [DiagramStage.Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}



open Ground.RowRank
namespace Row

def boundTo (e : State R.D R.I) (q : R.D) (i j : R.I) :=
  ∀ r : Above q, here (R:=R) e r → R.ground.has r.val i → R.ground.has r.val j

def Contracts (e : State R.D R.I) (q : R.D) :=
  ∀ i : R.I, has e i → ∀ j : R.I, has e j → boundTo e q i j →
    ∀ r : Above q, here (R:=R) e r → follows R.ground r i j

theorem contracts (q : R.D) : Possible (fun e => Contracts e q) := by
  have k := Possible.each (D:=R.D) (I:=R.I) fun i : R.I =>
    Possible.each fun j : R.I => Possible.each fun r : Above q =>
      Possible.given fun t : ∃ s : Above q, s ≤ r ∧ R.ground.has s.val i ∧
        ¬R.ground.has s.val j => Possible.choose t
  apply (k.and (aboveTest (R:=R) q)).map
  intro e a i d j b f r y s u l
  apply Classical.byContradiction
  intro n
  obtain ⟨w,v,o,h,g⟩ := a.1 i d j b r ((a.2 _).mpr y.1) ⟨s,u,l,n⟩
  exact g (f w ⟨(a.2 _).mp v,downInitial o y.2⟩ h)

def atDigit (h : Good R e) (g : R.V e) (i : R.I) (m : μ) (j : R.I) :=
  Material.edge g (Material.Language.pair (h.labAt i) (h.read.num m)) (h.labAt j)

structure TableFor (h : Good R e) (q : R.D) (g : R.V e) : Prop where
  nums : ListTest R.C μ e
  all : ∀ i, has e i → ∀ j, has e j → ∃ m, has e m ∧ atDigit h g i m j
  unique : ∀ i, has e i → ∀ m, has e m → ∀ j, has e j → ∀ l, has e l →
    boundTo e q i j → boundTo e q i l → atDigit h g i m j → atDigit h g i m l → j = l

variable {A : DiagramForcing.Basis (H q) R.I ArraySize.K}
  {T : Lines (R:=R) q A.Below (Entry R)}
  {h : Good R e}

theorem readDigit [Material.Sets (R.V e)]
    (u : Prepared (fun b : A.Below => b.val) keyName T e)
    (s : (picture (fun b : A.Below => b.val) keyName T).Supported q)
    (k : Keys R e) (v : has e i) {m : μ} (w : has e m) (y : has e j)
    (t : atDigit h (h.read.see (picture (fun b : A.Below => b.val) keyName T).name) i m j) :
    ∃ r, here (R:=R) e r ∧ Accepts T e r (atIndex i m) j := by
  obtain ⟨r,a,d,l,b,o,_,z,x,p,f,g⟩ := (u.edges h s _ _).mp t
  rw [k.name h o] at f
  obtain ⟨c,n⟩ := Material.Language.pair_eq f
  have eq : atIndex i m = a := Ground.Packet.ext
    (h.read.num_inj k.nums.toDigits w (k.read _ o).2 n)
    (by intro t; cases t; exact h.distinct v (k.read _ o).1 c)
  rw [eq,h.distinct y z g]
  exact ⟨r,b,d,x,p⟩

theorem writeDigit (u : Prepared (fun b : A.Below => b.val) keyName T e)
    (s : (picture (fun b : A.Below => b.val) keyName T).Supported q)
    (k : Keys R e) (b : Lookup T e) (v : has e i) (y : has e j)
    {r : Above q} (z : here (R:=R) e r) (a : ∃ m, Accepts T e r (atIndex i m) j) :
    ∃ m, has e m ∧ atDigit h (h.read.see
      (picture (fun b : A.Below => b.val) keyName T).name) i m j := by
  obtain ⟨m,d,n,w,g,p⟩ := b r z i v j y a
  exact ⟨m,n,(u.edges h s _ _).mpr ⟨r,atIndex i m,d,j,z,k.make i v m n,w,y,g,p,
    (k.name h (k.make i v m n)).symm,rfl⟩⟩

end Row

open Row
variable {c : Bin R.I} {x y : R.Point}

theorem Pair.table (s : Pair (input x y) p c) :
    Possible (fun e => (R.run.filter e).seen s.endMark →
      ∀ h : Good R e, Family R e → ∀ [Material.Sets (R.V e)], ∃ g, TableFor h s.q g) := by
  let A := s.outer.basis (a:=s.a) rfl
  let L := s.firstRules.rankTable A
  have a := prepareLines (fun b => b.val) keyName L
  have p := translated (A:=A) keyName keyOld keyShift (s.firstRules.rankSide A)
  have l := Possible.each fun r => Possible.each fun i => Possible.each fun j =>
    realizeTest (R:=R) (B:=A) _ (s.firstRules.rankDense A r i j)
  apply ((((aboveTest (R:=R) s.q).and l).and a).and
    ((Row.keys R).and ((Row.lookup L).and (Row.contracts s.q)))).map
  rintro e ⟨⟨⟨m,test⟩,u⟩,k,l,b⟩ ⟨v,r,f,z⟩ h w _
  have q : (Event.down e.d).seen s.q := ⟨r,f,Order.trans s.over z⟩
  let inputRow : A.Trial := ⟨e.F,1,v⟩
  have d := s.firstRules.fixedRank A inputRow
  refine ⟨h.read.see (picture (fun b : A.Below => b.val) keyName L).name,k.nums,?_,?_⟩
  · intro i g j y
    obtain ⟨r,o',a⟩ := h.holds w.located g q
    obtain ⟨r',w',a'⟩ := h.holds w.located y q
    obtain ⟨z,v,c,e⟩ := h.common o' w'
    apply writeDigit u p k l g y v
    exact test z ((m _).mpr v.1) i g j y inputRow rfl
      (R.ground.mono c a) (R.ground.mono e a')
  intro i f m u' j g z l' j' z' x y
  obtain ⟨r,a,c⟩ := readDigit u p k f u' g x
  obtain ⟨r',a',c'⟩ := readDigit u p k f u' l' y
  obtain ⟨w,d',s₁,s₂⟩ := h.common a a'
  obtain ⟨i₁,j₁,n₁⟩ := d _ _ _ c
  obtain ⟨i₂,j₂,n₂⟩ := d _ _ _ c'
  exact detects s.outer.pos (s.firstRules.routed A) inputRow (r:=w)
    (R.ground.mono s₁ i₁) (R.ground.mono s₁ j₁) (R.ground.mono s₂ j₂)
    (b i f j g j' w d') (b i f z l' z' w d')
    (((later s.outer.pos (s.firstRules.routed A) inputRow s₁ i₁ j₁).trans n₁).trans
      ((later s.outer.pos (s.firstRules.routed A) inputRow s₂ i₂ j₂).trans n₂).symm)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
