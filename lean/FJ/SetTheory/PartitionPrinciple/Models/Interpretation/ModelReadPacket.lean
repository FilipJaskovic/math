import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelPackets

/-! Reading the input of the doubled graph, including its two
check constants and the common singleton argument. -/
namespace Material
open SymmetricTree
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V]
open DiagramForcing LocalClasses
variable [Pairing V] {A : Dictionary} {a : Form}
variable {P Q : a.Val → Prop} {R : a.Val → a.Val → Prop}
  {r x y B H : V}

variable {c t u : V}
omit [Sets V] in
theorem readPacket {tag : DiagramForcing.Two} {f : PUnit.{2} → a.Val} (k : Read ((A PUnit.{2}).code PUnit.unit) c)
    (s : Read ((A DiagramForcing.Two).code tag) t) (z : Read (A.pure a (f PUnit.unit)) x) :
    Read (A.pure (.packet DiagramForcing.Two PUnit.{2} a) ⟨tag,f⟩) (wrap c t x) := by
  apply s.paired
  constructor
  · rintro ⟨⟩
    exact ⟨_,Pairing.mem.mpr (.inl rfl),k.paired z⟩
  intro y h
  have g := (Pairing.mem.mp h).elim id id
  subst y
  exact ⟨PUnit.unit,k.paired z⟩

omit [Sets V] in
theorem Displays.doubled (s : Displays A a P (el B)) (k : Read ((A PUnit.{2}).code PUnit.unit) c)
    (l : Read ((A DiagramForcing.Two).code DiagramForcing.Two.lo) t) (r : Read ((A DiagramForcing.Two).code DiagramForcing.Two.hi) u) :
    Displays A (.packet DiagramForcing.Two PUnit.{2} a) (Assemble.twoCopies P) (wrapped t u c B) := by
  constructor
  · rintro ⟨i,f⟩ h
    obtain ⟨y,m,p⟩ := s.occurs (f PUnit.unit) (h PUnit.unit)
    cases i
    · exact ⟨_,⟨y,m,.inl rfl⟩,readPacket (f:=f) k l p⟩
    exact ⟨_,⟨y,m,.inr rfl⟩,readPacket (f:=f) k r p⟩
  rintro _ ⟨y,m,w⟩
  obtain ⟨i,g,p⟩ := s.only _ m
  rcases w with rfl|rfl
  · exact ⟨⟨DiagramForcing.Two.lo,fun _ => i⟩,fun _ => g,readPacket (f:=fun _ => i) k l p⟩
  exact ⟨⟨DiagramForcing.Two.hi,fun _ => i⟩,fun _ => g,readPacket (f:=fun _ => i) k r p⟩

omit [Sets V] [Pairing V] in
theorem differentTags (l : Read ((A DiagramForcing.Two).code DiagramForcing.Two.lo) t)
    (r : Read ((A DiagramForcing.Two).code DiagramForcing.Two.hi) u) : t ≠ u := by
  rintro rfl
  exact DiagramForcing.Two.noConfusion ((A DiagramForcing.Two).sep (l.matchAt r))

end Material
#print axioms Material.Displays.doubled
