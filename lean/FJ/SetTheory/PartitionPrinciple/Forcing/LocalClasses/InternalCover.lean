import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.RestrictClasses
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ArbitraryRank

/-! Restrict an interpreted list to the prescribed target. A relation
describes its possible presentations as pure sets. No simultaneous
choice of representative trees is made. -/

namespace Assemble.Reduction
open SymmetricTree Tree DiagramStage.Construction.Setup
variable {Z B E : Type 1} {X : Pure}

structure Presents (Z : Type 1) (X : Pure) (p : Z → Pure → Prop) : Prop where
  gives : ∀ z, ∃ w, Member w X ∧ p z w
  separates : ∀ {z t w v}, p z w → p t v → w ≈ₜ v → z = t

def lists (A : Dictionary) (X : Pure) (p : Z → Pure → Prop)
    (a : B → Pure) (s : Pure) (e : E) (b : B) (z : Z) :=
  ∃ w, Member w X ∧ p z w ∧ hit A s e (a b) w

def covers (a : B → Pure) (x : Pure) := ∃ b, x ≈ₜ a b

def asCover {p : Z → Pure → Prop} (a : B → Pure)
    (Y : Presents Z X p) {A : Dictionary} {s : Pure}
    (k : PartialList A E X (covers a) s) : PartialCover E B Z where
  graph := lists A X p a s
  functions e := by
    rintro b z t ⟨w,_,h,g⟩ ⟨v,_,l,y⟩
    exact Y.separates h l (k.function e _ _ _ _ (Eqv.refl _) g y)
  covers z := by
    obtain ⟨w,g,h⟩ := Y.gives z
    obtain ⟨e,i,o⟩ := k.covers w g
    obtain ⟨b,x⟩ := k.within e i w o
    obtain ⟨r,l,v⟩ := o
    exact ⟨e,b,w,g,h,r,l,Member.respects (pair_match x (Eqv.refl _)) (Eqv.refl _) v⟩

theorem converts {p : Z → Pure → Prop} (a : B → Pure)
    (Y : Presents Z X p) {A : Dictionary} {s : Pure}
    {P : Pure → Prop} (r : ∀ x, P x → covers a x)
    (k : PartialList A E X P s) : Nonempty (PartialCover E B Z) :=
  ⟨asCover a Y (A:=A) (s:=s) ⟨fun e i z h => r i (k.within e i z h),
    k.function,k.covers⟩⟩

end Assemble.Reduction
#print axioms Assemble.Reduction.converts
