import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryClosure
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.RecordSize
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.Rounds

/-! A direct chain bound. Below each proper initial segment keep the coordinates
of one old condition per restriction to the preceding coordinates. Every
condition of an antichain must eventually be its own representative. -/
namespace DiagramStage.Construction
noncomputable section
variable {A B C D : Type 1}

open DiagramForcing HorizontalSuffix
variable {I κ M : Type 1}

theorem Size.unionPred [Capacity M] {L : Type _} {p : L → I → Prop} (h : Size M L)
    (k : ∀ l, Size M (Subtype (p l))) : Size M {i : I // ∃ l, p l i} := by
  apply (h.pair k).image (fun v => ⟨v.2.val,v.1,v.2.property⟩)
  rintro ⟨i,l,e⟩
  exact ⟨⟨l,i,e⟩,rfl⟩

theorem ShortDomain.ofThin {p : I → Prop} (a : HorizontalSuffix.Thin p) :
    ShortDomain M (Subtype p) := by
  obtain ⟨u,v⟩ := a
  apply ShortDomain.ofCount
  refine (Size.same Nat).via (fun i => Classical.choose (v i.val i.property)) ?_
  intro i j e
  have h := Classical.choose_spec (v i.val i.property)
  dsimp only at e
  rw [e,Classical.choose_spec (v j.val j.property)] at h
  exact Subtype.ext (Option.some.inj h).symm

namespace Collection
variable (z : Rounds M)
variable (op : (I → Prop) → I → Prop)

def step (a : z.A) (f : ∀ b : z.A, z.lt b a → I → Prop) : I → Prop :=
  op (fun x => ∃ b : Prior z.lt a, f b.val b.property x)

def stage : z.A → I → Prop :=
  z.wf.fix (C:=fun _ => I → Prop) (step z op)

def previous (a : z.A) (i : I) :=
  ∃ b : Prior z.lt a, stage z op b.val i

def all (i : I) := ∃ a, stage z op a i

theorem computed (a : z.A) : stage z op a = op (previous z op a) := by
  unfold stage
  rw [WellFounded.fix_eq]
  rfl

theorem small [Capacity M] (h : ∀ p, Size M (Subtype p) → Size M (Subtype (op p))) :
    Size M (Subtype (all z op)) := by
  apply Size.unionPred z.size
  intro a
  induction a using z.wf.induction with
  | h a ih =>
    rw [computed]
    apply h
    exact Size.unionPred (z.size.sub _) (fun b => ih b.val b.property)


theorem catchesSmall {p : I → Prop} (hp : ShortDomain M (Subtype p)) :
    ∃ a, ∀ i, p i → all z op i → previous z op a i := by
  have t := hp.sub (fun i => all z op i.val)
  let f (i : {x : Subtype p // all z op x.val}) := Classical.choose i.property
  obtain ⟨a,w⟩ := z.bound t f
  exact ⟨a,fun i u b => ⟨⟨_,w ⟨⟨i,u⟩,b⟩⟩,Classical.choose_spec b⟩⟩

theorem catches {p : I → Prop} (hp : HorizontalSuffix.Thin p) :
    ∃ a, ∀ i, p i → all z op i → previous z op a i :=
  catchesSmall z op (ShortDomain.ofThin hp)

theorem below (a : z.A) (i : I) (h : op (previous z op a) i) : all z op i :=
  ⟨a, by rw [computed]; exact h⟩

end Collection

end
end DiagramStage.Construction

namespace DiagramForcing.Bits
open DiagramStage.Construction
noncomputable section
variable {I κ M : Type 1} [Capacity M]

def rowsUsed (c : Bits I κ) (i : I) := ∃ k v, c.bit i k v

theorem few (c : Bits I κ) : ShortDomain κ (Subtype c.rowsUsed) := by
  apply c.short.image (fun i => ⟨i.val.1,i.val.2,i.property⟩)
  rintro ⟨x,k,b,h⟩
  exact ⟨⟨(x,k),b,h⟩,rfl⟩

def part (c : Bits I κ) (u : I → Prop) : Bits (Subtype u) κ where
  bit i k v := c.bit i.val k v
  clear := c.clear
  thin := by
    classical
    obtain ⟨E,s,f,h⟩ := c.thin
    let g (p : I × κ) : Option (Subtype u × κ) :=
      if e : u p.1 then some (⟨p.1,e⟩,p.2) else none
    refine ⟨E,s,fun n => (f n).bind g,?_⟩
    rintro ⟨i,k⟩ j b w
    obtain ⟨n,t⟩ := h i j b w
    exact ⟨n,by dsimp only; rw [t]; exact dif_pos k⟩


theorem equalOn {c d : Bits I κ} {u : I → Prop} (h : c.part u = d.part u)
    {i k b} (v : u i) (a : c.bit i k b) : d.bit i k b := by
  change (d.part u).bit ⟨i,v⟩ k b
  rw [← h]
  exact a

variable (A : Bits I κ → Prop)

abbrev Window (u : I → Prop) :=
  {b : Bits (Subtype u) κ // ∃ c, A c ∧ c.part u = b}

def chosen {u} (b : Window A u) := Classical.choose b.property

def addRows (u : I → Prop) (i : I) := ∃ b : Window A u, (chosen A b).rowsUsed i

def bank (M : Type 1) [Capacity M] := Collection.all (rounds M) (addRows A)

theorem smallBank (bound : Size M κ) : Size M (Subtype (bank A M)) := by
  letI := bound.fitsRows
  apply Collection.small
  intro u h
  exact Size.unionPred ((h.bits bound).sub _) (fun b => (few (chosen A b)).fits)

def Antichain := ∀ c d, A c → A d → c.Agree d → c = d

theorem sits (bound : Size M κ) (a : Antichain A) (c : Bits I κ) (h : A c) :
    ∀ i, c.rowsUsed i → bank A M i := by
  have e : ShortDomain M (Subtype c.rowsUsed) := by
    obtain ⟨J,h,w⟩ := c.few
    letI := bound.fitsRows
    exact ⟨J,h.lift,w⟩
  obtain ⟨n,k⟩ := Collection.catchesSmall (rounds M) (addRows A) e
  let u := Collection.previous (rounds M) (addRows A) n
  let w : Window A u := ⟨c.part u,c,h,rfl⟩
  let d := chosen A w
  have f : A d ∧ d.part u = c.part u := Classical.choose_spec w.property
  have t : ∀ i, d.rowsUsed i → bank A M i :=
    fun i p => Collection.below (rounds M) (addRows A) n i ⟨w,p⟩
  have e : c.Agree d := by
    intro i j v b s r
    exact d.clear (equalOn f.2.symm (k i ⟨j,v,s⟩ (t i ⟨j,b,r⟩)) s) r
  rw [a c d h f.1 e]
  exact t

theorem chainBound (a : Antichain A) (bound : Size M κ) : Size M (Subtype A) := by
  apply ((smallBank A bound).bits bound).via (fun c => c.val.part (bank A M))
  intro c d e
  apply Subtype.ext
  apply a _ _ c.property d.property
  intro i k v b x y
  exact d.val.clear (equalOn e (sits A bound a c.val c.property i ⟨k,v,x⟩) x) y

theorem chain (a : Antichain A) (bound : Size RowLength κ) : Size RowLength (Subtype A) :=
  chainBound A a bound

end
end DiagramForcing.Bits
