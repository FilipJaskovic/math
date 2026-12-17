import FJ.SetTheory.PartitionPrinciple.Models.Wide.PartialEdges
import FJ.SetTheory.PartitionPrinciple.Models.Wide.DecideSupport
import FJ.SetTheory.PartitionPrinciple.Models.Wide.ToSubset

/-! Use the rows indexed by actual labels as representatives for the
input quotient. Occurrence at a contraction can be checked by one
witness of row equality in the original diagram. -/
namespace DiagramForcing.Ground
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I G H M V A : Type 1} [Order D] [Group G]
  [Action G I] [Action G D] [OrderedAction G D] [Group H] [Action H I]
  {J : Ground D I G} {p q : D} [Action H (Above q)] [OrderedAction H (Above q)]
  {full : D → Prop}
local notation "K" => ArraySize.K

open Arrays Rows.Presentation Language
namespace Rules
variable {Z : Data J p q H K M V A full} (k : Rules Z) (B : Basis H I K)

variable (R : Rows J K q)
  {r s t : Above q} {i j : I} {F : I → K → Bool}

def liveAt (F : I → K → Bool) (r : Above q) (i : I) :=
  J.has r.val i ∧ Sees F r.val (R.domain i)

def atRows (F : I → K → Bool) : Tokens (Above q) I :=
  ⟨liveAt R F,fun _ i _ j t => Same F t.val (R.row i) (R.row j)⟩

def rep (l : liveAt R F r i) : R.Rep F r :=
  ⟨R.row i,R.admitted i,Window.supported l.1,by
    obtain ⟨a,b,c,d⟩ := l.2
    exact ⟨a,b,c,R.canonical d⟩⟩

def cls (l : liveAt R F r i) : R.Classes F r := Quotient.mk _ (rep R l)

def occursAt (F : I → K → Bool) (r : Above q) (i : I) (s : Above q) :=
  s ≤ r ∧ ∃ a, R.stock.allows a ∧ Supports s.val a ∧ Same F r.val (R.row i) a

theorem occurs (l : liveAt R F r i) (s : Above q) (cap : J.Intersections q) :
    (R.family F cap).occurs (r:=r) (cls R l) s ↔ occursAt R F r i s := by
  constructor
  · rintro ⟨h,a,b⟩
    change R.Classes F s at a
    obtain ⟨y,rfl⟩ := Quotient.exists_rep a
    exact ⟨h,y.val,y.property.1,y.property.2.1,Quotient.exact b.symm⟩
  rintro ⟨h,a,u,z,b⟩
  exact ⟨h,Quotient.mk _ ⟨a,R.localBelow F h (rep R l) u z b⟩,Quotient.sound b.symm⟩

omit [Action H (Above q)] [OrderedAction H (Above q)] in
theorem occursOpen (r : Above q) (i : I) (s : Above q) :
    B.locally (fun x => occursAt R x.val r i s) := by
  rintro x ⟨a,y,t,h,c,j,k,z⟩
  exact ⟨c.bits,k,fun _ l => ⟨a,y,t,h,c,j,l,z⟩⟩

theorem fixesVertex (c : B.Below)
    (l : B.onAll c.val (fun x => liveAt R x.val r i)) :
    ∃ d, ∃ v : Vertex (Above q), c.val.Extends d ∧ v.root = r ∧
      ∀ x : B.Trial, d.Read x.val →
        ∀ g : liveAt R x.val r i, (R.family x.val Z.pos.cap).support (r:=r) (cls R g) = v := by
  let P := fun x : B.Trial => occursAt R x.val r i
  have a (x : B.Trial) (h : c.val.Read x.val) :
      ∃ v : Vertex (Above q), v.root = r ∧ B.matchesAt P x v :=
    ⟨(R.family x.val Z.pos.cap).support (r:=r) (cls R (l x h)),rfl,
      fun s => (occurs R (l x h) s _).symm⟩
  obtain ⟨d,v,y,t,p⟩ := B.decideVertex Z.paths.spine P r c
    (fun x _ s => occursOpen B R r i s x) a
  refine ⟨d,v,y,t,fun x e g => Vertex.ext t.symm ?_⟩
  exact fun s => (occurs R g s _).trans (p x e s)

theorem flat (l : liveAt R F r i) (u : Z.window.low R.domain F) :
    Z.window.flat ((R.family F Z.pos.cap).support (r:=r) (cls R l)) := by
  obtain ⟨b,k,t,a⟩ := l.2
  have w : q ≤ b.dia := k.symm ▸ r.over
  have h := u b i w t (k.symm ▸ l.1) a
  have eq : (⟨b.dia,w⟩ : Above q) = r := Above.ext k
  rw [eq] at h
  exact (occurs R l _ _).mpr ⟨Z.window.below _,R.row i,R.admitted i,
    Window.supported (r:=Z.window.part r) h,Same.refl _ _ _⟩

end Rules
end
end DiagramForcing.Ground
