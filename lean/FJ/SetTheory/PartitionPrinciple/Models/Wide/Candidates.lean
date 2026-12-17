import FJ.SetTheory.PartitionPrinciple.Models.Wide.ReadRecord

/-! A candidate record is witnessed by a local representative, an
equality at the root, and a full diagram naming the record. Each of
these witnesses survives on an open neighbourhood. -/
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

variable (Z) in
def candidate (F : I → K → Bool) (r : Above q) (i : I) (s : Above q)
    (z : A × V × Bits V K) :=
  ∃ a : R.Rep F s, Same F r.val (R.row i) a.val ∧ R.SupportsRecord Z.chart F a z

theorem candidateOpen (s : Above q) (z : A × V × Bits V K) :
    B.locally (fun x => candidate Z R x.val r i s z) := by
  rintro x ⟨⟨a,b,u,m,y,l,t⟩,⟨d,g,h,w⟩,v,f,p,k,e,rfl⟩
  obtain ⟨d₁,l₁,g₁,w₁⟩ := Bits.addTo (c:=m.bits) (d:=d.bits) l h
  obtain ⟨d₂,w₂,l₂,w₃⟩ := Bits.addTo (d:=v.bits) w₁ k
  refine ⟨d₂,w₃,fun j r' => ?_⟩
  let a' : R.Rep j.val s := ⟨a,b,u,m,y,(l₁.next w₂).readBelow r',t⟩
  exact ⟨a',⟨d,g,(g₁.next w₂).readBelow r',w⟩,v,f,p,l₂.readBelow r',e,rfl⟩

theorem offer (c : B.Below)
    (l : B.onAll c.val (fun x => liveAt R x.val r i))
    (p : B.onAll c.val (fun x => occursAt R x.val r i s)) :
    ∃ z, ∃ x : B.Trial, c.val.Read x.val ∧ candidate Z R x.val r i s z := by
  obtain ⟨x,h⟩ := B.hasTrial c.property
  obtain ⟨e,a,b,u,y⟩ := p x h
  have j := R.localBelow x.val e (rep R (l x h)) b u y
  obtain ⟨m,g,v,t⟩ := j.2.2
  obtain ⟨d,o,k,f⟩ := y
  obtain ⟨d₁,l₁,g₁,w₁⟩ := Bits.addTo (d:=m.bits) h v
  obtain ⟨d₂,w₂,l₂,_⟩ := Bits.addTo (d:=d.bits) w₁ k
  obtain ⟨_,l₃,v',_,_,y',rfl,h'⟩ :=
    R.projectsDensely Z.wide t d₂ (g₁.next w₂)
  obtain ⟨x',p'⟩ := B.hasTrial (c.property.next ((l₁.next w₂).next l₃))
  have s' : s.val ≤ v'.dia := by rw [← g]; exact h'.1
  obtain ⟨v₁,rfl⟩ := Z.chart.fills _ y' _ h'.2.1
  let a' : R.Rep x'.val s := ⟨a,b,u,m,g,((g₁.next w₂).next l₃).readBelow p',t⟩
  have z : R.Witness s.val a v' (Z.chart.slot _ y' v₁) :=
    ⟨s',h'.2⟩
  exact ⟨_,x',((l₁.next w₂).next l₃).readBelow p',a',⟨d,o,(l₂.next l₃).readBelow p',f⟩,
    v',y',v₁,p',z,rfl⟩

theorem chooseRecord (c : B.Below)
    (l : B.onAll c.val (fun x => liveAt R x.val r i))
    (p : B.onAll c.val (fun x => occursAt R x.val r i s)) :
    ∃ d m, c.val.Extends d ∧ B.onAll d (fun x => ∀ g : liveAt R x.val r i,
      (k.reading R x.val).shows (r:=r) (cls R g) s m) := by
  obtain ⟨z,⟨x,h,v⟩,e⟩ := k.records.least _ (offer (Z:=Z) B R c l p)
  obtain ⟨t,u,b⟩ := candidateOpen (Z:=Z) B R s z x v
  obtain ⟨d,y,o,_⟩ := Bits.addTo h u
  refine ⟨d,Z.pack z,y,fun x' j g => ?_⟩
  obtain ⟨a,v',t'⟩ := b x' (o.readBelow j)
  have order := (p x' (y.readBelow j)).1
  refine ⟨order,Quotient.mk _ a,Quotient.sound v'.symm,z,⟨⟨a,rfl,t'⟩,?_⟩,rfl⟩
  rintro z' ⟨a',b',t''⟩
  have u' : Same x'.val s.val a'.val a.val := Quotient.exact b'
  exact e z' ⟨x',y.readBelow j,a',v'.chain (u'.symm.up order),t''⟩

end Rules
end
end DiagramForcing.Ground
