import FJ.Combinatorics.HadamardOrders.Conjugation
import FJ.Combinatorics.HadamardOrders.Partition

/-! The diagonal label also pairs two disjoint ports. Swap the
column groups and read the second port in reverse on both axes.
This gives a common expansion for the two kinds of symmetric labels. -/
namespace Skew.Band
open Index Poly Numbering Quartic
open scoped Classical
private local instance (n : Nat) : Index (Bits n) := bitsIndex n
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {α β κ : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  [Index κ] [DecidableEq κ] {L r b n : Nat} {s : Int}

abbrev Twin (L : Nat) := Bool × Point L

def twinMask (r : Nat) (i j : Twin L) : Bool :=
  if i.1 = j.1 then false else if i.2.1 = j.2.1 then
    if i.1 then decide (delta j.2.2 i.2.2 < r) else decide (delta i.2.2 j.2.2 < r)
  else true

def toTwin (x : Twin L × κ) : Bool × Point L × κ :=
  (x.1.1,(x.1.1 ^^ x.1.2.1,if x.1.2.1 then rev x.1.2.2 else x.1.2.2),x.2)

theorem toTwin_unique : Unique (toTwin (L:=L) (κ:=κ)) := by
  let back (i : Bool × Point L × κ) : Twin L × κ :=
    ((i.1,i.1 ^^ i.2.1.1,if i.1 ^^ i.2.1.1 then rev i.2.1.2 else i.2.1.2),i.2.2)
  apply Unique.inv _ back
  · rintro ⟨⟨a,j,x⟩,i⟩; cases a <;> cases j <;> simp [toTwin,back]
  · rintro ⟨a,⟨j,x⟩,i⟩; cases a <;> cases j <;> simp [toTwin,back]

theorem rev_gap (i j : Fin L) : delta (rev i) (rev j) = delta j i := by
  simp [delta,rev]
  split <;> split <;> omega

theorem Label.twin {M : Mat (Point L × κ)} (m : Label M (area r) s) :
    Label (change toTwin (doubled 1 M)) (twinMask r) s := by
  have v := double_norm (s:=1) m.gram (by decide)
  have e : (doubled 1 M)ᵀ = doubled 1 M := by
    have d : 1 •ₘ Mᵀ = Mᵀ := by ext; simp
    rw [doubled,d,quad_tr,tr_tr]
    rfl
  refine ⟨by rw [replace_tr,e],Numbering.norm toTwin_unique v,?_⟩
  rintro ⟨⟨i,a,x⟩,u⟩ ⟨⟨j,b,y⟩,v⟩
  have h := m.signs (toTwin ((i,a,x),u)).2 (toTwin ((j,b,y),v)).2
  have k := m.signs (toTwin ((j,b,y),v)).2 (toTwin ((i,a,x),u)).2
  cases i <;> cases j <;> cases a <;> cases b <;>
    simp [Poly.change,toTwin,doubled,quad,twinMask,area,rev_gap] at h k ⊢ <;> assumption

def showsMask (E : α → α → Prop) (m : β → β → Bool) :=
  ∃ e : α → β, Unique e ∧ ∀ x y, E x y ↔ m (e x) (e y) = true

/-- Either a distinguished port, or two ordinary ports closed under
transposition. Sites are numbered independently on each of the groups. -/
def Ports (n b : Nat) (E : α → α → Prop) :=
  ∃ (L r : Nat) (C : Mat (Point L)) (p : Bool),
    0 < L ∧ r ≤ L ∧ L+r = n ∧ Projective C ∧ Derives p (b+1) r ∧
    (showsMask E (area (L:=L) r) ∨ showsMask E (twinMask (L:=L) r))

structure Pinned (M : Mat (α × κ)) (E : α → α → Prop) (s : Int) : Prop where
  symm : Mᵀ = M
  gram : Norm M s
  entry : ∀ i j, On (E i.1 j.1) (M i j)

theorem Label.renumber {m : β → β → Bool} {E : α → α → Prop}
    {M : Mat (β × κ)} (d : Label M m s) (h : showsMask E m) :
    ∃ V : Mat (α × κ), Pinned V E s := by
  obtain ⟨f,u,v⟩ := h
  let g (x : α × κ) := (f x.1,x.2)
  have w : Unique g := by
    rintro ⟨i,x⟩
    obtain ⟨j,r⟩ := u i
    exact ⟨(j,x),fun t => by simp [g,r,Prod.ext_iff]⟩
  refine ⟨Poly.change g M,by rw [replace_tr,d.symm],Numbering.norm w d.gram,?_⟩
  intro i j
  have a := d.signs (g i) (g j)
  change On _ (M (g i) (g j))
  rw [v]
  change On (m (g i).1 (g j).1 = true) _
  split at a
  · exact ⟨fun _ => a,fun e => False.elim (e (by assumption))⟩
  · exact ⟨fun e => False.elim (by contradiction),fun _ => a⟩

theorem Ports.exists_label {E : α → α → Prop} (d : Ports n b E) :
    ∃ V : Mat (α × PanelIndex (Bits b)), Pinned V E (512*2^b*n) := by
  obtain ⟨L,r,C,p,l,a,rfl,c,z,h⟩ := d
  obtain ⟨M,k⟩ := from_projective l a c z
  rw [Int.natCast_add]
  rcases h with t|t
  · exact k.renumber t
  · exact k.twin.renumber t

end Skew.Band
