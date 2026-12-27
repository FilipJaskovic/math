import FJ.Combinatorics.MaximalDeterminants.GridExposure
import FJ.Combinatorics.MaximalDeterminants.RankTail

/-! Conditional rank estimates, with the full prediction fixed. -/

namespace FJ.MaxDet.Recovery

variable {α β γ η : Type} [DecidableEq α] [DecidableEq β]

def pad (R : List α) (C : List β) (X : Matrix α β) : Matrix α β :=
  fun i j => if i ∈ R ∧ j ∈ C then X i j else 0

namespace Grid

variable [DecidableEq γ] [DecidableEq η]
  {q : Grid α β γ η} {y : Guess α β η} {w b : Rat} {x z : Bits} {h a M : Nat}

theorem one (g : q.Common w) (hz : z.length = q.count) (y : Guess α β η)
    (u v : Bits) (c e : Bool) (l : u.length+1+v.length = q.count) :
    ∃ (L : α → Rat) (R : β → Rat), ∀ i ∈ q.A, ∀ j ∈ q.B,
      q.H (q.vary y z (u++c::v)) i j - q.H (q.vary y z (u++e::v)) i j = L i*R j := by
  obtain ⟨⟨s,t⟩,_,d⟩ := one_coordinate q.cells u v c e l
  let f := q.vary y z (u++c::v)
  let r := q.vary y z (u++e::v)
  have hc : (u++c::v).length = q.count := by simp; omega
  have he : (u++e::v).length = q.count := by simp; omega
  have hf : f.length = q.count := q.vary_size y hz hc
  have hr : r.length = q.count := q.vary_size y hz he
  refine ⟨fun i => if i ∈ q.U then 0 else if q.row i = s then
      q.left i t*(readSign q.cells f (s,t)-readSign q.cells r (s,t)) else 0,
    fun j => if j ∈ q.V then 0 else if q.col j = t then q.right s j else 0,?_⟩
  intro i hi j hj
  by_cases a : i ∈ q.U ∨ j ∈ q.V
  · rw [(g.fixed f r hf hr i hi j hj a).1]; rcases a with h|h <;> simp [h,r,Rat.sub_self]
  rw [(g.same f hf i hi (by grind) j hj (by grind)).1,
      (g.same r hr i hi (by grind) j hj (by grind)).1,pattern,pattern]
  by_cases b : (q.row i,q.col j) = (s,t)
  · simp only [Prod.mk.injEq] at b
    simp only [b.1,b.2,if_neg (show i ∉ q.U by grind),if_neg (show j ∉ q.V by grind),
      ↓reduceIte]; grind
  have v : readSign q.cells f (q.row i,q.col j) = readSign q.cells r (q.row i,q.col j) := by
    unfold f r vary
    rw [read_splice _ hz hc,read_splice _ hz he,d _ b]
  rw [v,Rat.sub_self]
  simp only [Prod.mk.injEq] at b
  grind

noncomputable def predicted (q : Grid α β γ η) (y : Guess α β η) (a : Nat) (x : Bits) :=
  pad q.I q.J (y.predict q.J q.col q.n a (q.S x))

noncomputable def rank (q : Grid α β γ η) (a : Nat) (y : Guess α β η) (x : Bits) :=
  excess q.A q.B (addM (q.H x) (q.predicted y a x)) q.cutoff

theorem frozen (g : q.Common w) (t : y.sampled ⊆ q.I) (hz : z.length = q.count)
    (hx : x.length = q.count) (a : Nat) :
    q.predicted y a (q.vary y z x) = q.predicted y a z := by
  funext i j
  unfold predicted pad
  split
  · next h =>
      exact y.locality _ _ _ _ (fun _ u _ v => known g hz hx (t u) v (.inl u))
        (fun _ u _ v => known g hz hx u (List.mem_filter.mp v).1 (.inr v)) h.1 h.2
  rfl

end Grid
end FJ.MaxDet.Recovery
