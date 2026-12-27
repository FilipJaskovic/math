import FJ.Combinatorics.MaximalDeterminants.PadMatrix

/-! Transfer from the larger orthogonal matrix to a perturbed restriction. -/

namespace FJ.MaxDet.Recovery

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β]
  {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k w : Rat} {h a M : Nat}

theorem Thin.few (p : Thin I J S n b R E C L X k) :
    1000*(E.length : Rat) ≤ n ∧ 1000*(L.length : Rat) ≤ n := by
  have t := Rat.mul_le_mul_of_nonneg_left p.budget
    (show 0 ≤ (E.length : Rat) from Rat.natCast_nonneg)
  have := p.ksmall
  have := p.missing
  have := p.sparse
  have := sq_nonneg k
  have := p.pos
  grind

namespace Grid

variable [DecidableEq γ] [DecidableEq η] {q : Grid α β γ η} {x : Bits}

def Good (q : Grid α β γ η) (a h M : Nat) (x : Bits) : Prop :=
  ∀ y ∈ q.candidates a h M, q.n/3 < q.rank a y x

theorem Valid.lines (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (p : Thin q.I q.J (q.S x) q.n b R E C L X k)
    (m : SampleSize q.n k w h) (s : 2000000000000*k ≤ a) (pay : 8*h*a*k ≤ M) :
    ∃ (Y : Matrix α β) (U : List α) (V : List β),
    q.n/3 < excess q.A q.B Y q.cutoff ∧ 1000*(U.length+V.length) ≤ 12*q.n ∧
    ∀ i ∈ q.A, i ∉ U → ∀ j ∈ q.B, j ∉ V → Y i j = pad R C X i j := by
  obtain ⟨y,hy,U,V,u,v,t⟩ := p.guess g.cols m s pay
  refine ⟨addM (q.H x) (q.predicted y a x),q.U++E++U,q.V++L++V,good y hy,?_,?_⟩
  · have c : 1000*((E.length + L.length + U.length + V.length)) ≤ 8*q.n :=
      Rat.natCast_le_natCast.mp (by
        simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
        have := p.few; grind)
    have := g.coverI; have := g.coverJ
    simp only [List.length_append]; omega
  intro i hi ri j hj cj
  simp only [List.mem_append,not_or] at ri cj
  have ii := g.insideI i hi ri.1.1
  have jj := g.insideJ j hj cj.1.1
  have ir := (List.mem_append.mp (p.rowSplit.symm.subset ii)).resolve_right ri.1.2
  have jc := (List.mem_append.mp (p.colSplit.symm.subset jj)).resolve_right cj.1.2
  obtain ⟨f,e⟩ := g.same x hx i hi ri.1.1 j hj cj.1.1
  simp only [addM,predicted,pad,ii,jj,ir,jc,true_and,↓reduceIte,t i ir ri.2 j jc cj.2,subM]
  grind

theorem Valid.transfer (g : q.Valid w b) (hx : x.length = q.count) (good : q.Good a h M x)
    (p : Thin q.I q.J (q.S x) q.n b R E C L X k)
    (m : SampleSize q.n k w h) (s : 2000000000000*k ≤ a) (pay : 8*h*a*k ≤ M)
    {r t : Rat} (hr : 0 ≤ r) (ht : 0 ≤ t) (cut : r+t = q.cutoff)
    (D : α → Rat) (W : List α) (small : 16*(W.length : Rat) ≤ q.n)
    (bound : ∀ i ∈ R, i ∉ W → D i ≤ r) :
    q.n*(t*t)/4 ≤ gramError R C X D := by
  obtain ⟨Y,U,V,f,l,e⟩ := g.lines hx good p m s pay
  have d : 16*W.length ≤ q.n :=
    Rat.natCast_le_natCast.mp (by rw [Rat.natCast_mul,Rat.natCast_ofNat]; exact small)
  have u := transfer_except (v := r) g.da U W V (padDiag R D) e (fun i _ h => by
    unfold padDiag; split
    · exact bound i (by assumption) h
    exact hr) hr ht (m := q.n/4) (by rw [cut]; omega)
  rw [pad_error g.da g.db p.dr p.dc (p.rsub.trans g.subI) (p.csub.trans g.subJ)] at u
  have v : 4*(q.n/4) = q.n := by have := g.mul4; omega
  have a : (4:Rat)*(q.n/4 : Nat) = q.n := by rw [← Rat.natCast_ofNat (a := 4),← Rat.natCast_mul,v]
  have z := congrArg (fun z : Rat => z*(t*t)) a
  grind

end Grid
end FJ.MaxDet.Recovery
