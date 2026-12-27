import FJ.Lattices.LongShadows.FanoReplacement

/-!
# Orienting the seven positions

Write the old triangle as a,b,c. The chosen change gives c,p,q.
A leading list disjoint from every four-position difference contains
c, so gives c,r,s. A change at a meets each of these outside pairs
once. Orienting the pairs makes a,p,r its triangle. This determines
all seven labels without having to count cosets.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Fano.System

variable {α : Type} [DecidableEq α] {k : Nat}
variable {S : System α k} {T U : List α} {a b c p q : α}

/-- In each block, the two differences detect the first and second bit.
The third basis label s lies on the triangle of the disjoint list. -/
structure Block (S : System α k) (T U : List α) where
  a : α
  b : α
  c : α
  p : α
  q : α
  r : α
  s : α
  first : S.Change T a b c p q
  second : S.Change T b c a p r
  line : S.Line U c r s
  off : ∀ x ∈ [a,b,p,q], x ∉ U

private theorem orient {x y : α} (d : S.Change T b c a x y)
    (u : S.Line U c p q) (hp : p ∉ T) (hq : q ∉ T) :
    p ∈ [x,y] ∨ q ∈ [x,y] := by
  have he := (u.flip d.new.lead).2 d.lost.2
  simp only [mem_changed, List.mem_cons, List.not_mem_nil] at he ⊢
  grind

private theorem reorder {x y : α} (d : S.Change T b c a x y)
    (hp : p ∈ [x,y]) (hq : q ∈ [x,y]) (hne : p ≠ q) : S.Change T b c a p q := by
  have he : p = x ∧ q = y ∨ p = y ∧ q = x := by
    simp only [List.mem_cons, List.not_mem_nil] at hp hq
    grind
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact d
  · exact d.swap

/-- A second single replacement identifies the two outside pairs. -/
theorem Change.complete (d : S.Change T a b c p q) (hu : S.lead U)
    (hoff : ∀ x ∈ [a,b,p,q], x ∉ U) :
    ∃ B : S.Block T U, B.a = a ∧ B.b = b ∧ B.c = c := by
  have ha := hoff a (by simp)
  have hb := hoff b (by simp)
  have hc : c ∈ U := by
    apply Classical.byContradiction
    intro hn
    exact hb (((d.old.flip hu).2 ha).mpr hn)
  obtain ⟨r, s, m, hr, hs⟩ := d.old.outside hu hc ha
  obtain ⟨x, y, d'⟩ := d.old.rotate.exchange
  have hpq : ∃ p' q', S.Change T a b c p' q' ∧ p' ∈ [x,y] ∧
      ∀ t ∈ [a,b,p',q'], t ∉ U := by
    rcases orient d' d.new d.p_out d.q_out with hp | hq
    · exact ⟨p, q, d, hp, hoff⟩
    · refine ⟨q, p, d.swap, hq, fun t ht => hoff t ?_⟩
      simp only [List.mem_cons, List.not_mem_nil] at ht ⊢
      grind
  have hrs : ∃ r' s', S.Line U c r' s' ∧ r' ∈ [x,y] := by
    rcases orient d' m hr hs with h | h
    · exact ⟨r, s, m, h⟩
    · exact ⟨s, r, m.swap, h⟩
  obtain ⟨p', q', d₁, hp', hoff'⟩ := hpq
  obtain ⟨r', s', u, hr'⟩ := hrs
  have hne : p' ≠ r' := fun h => hoff' p' (by simp) (h.symm ▸ u.second)
  exact ⟨⟨a,b,c,p',q',r',s',d₁,reorder d' hp' hr' hne,u,hoff'⟩, rfl, rfl, rfl⟩

namespace Block

variable (B : S.Block T U)

theorem r_out : B.r ∉ T := B.second.q_out

theorem s_out : B.s ∉ T := by
  intro hs
  exact B.r_out (((B.line.flip B.first.old.lead).1 B.first.old.third).mpr hs)

/-- In the basis a,c,s the nonzero positions have binary labels 1,2,...,7. -/
def pt (g : Fin 7) : α :=
  match g.val with
  | 0 => B.a
  | 1 => B.c
  | 2 => B.b
  | 3 => B.s
  | 4 => B.q
  | 5 => B.r
  | _ => B.p

theorem perm :
    ((List.finRange 7).map B.pt).Perm ([B.a,B.b,B.p,B.q] ++ [B.c,B.r,B.s]) := by
  change [B.a,B.c,B.b,B.s,B.q,B.r,B.p].Perm [B.a,B.b,B.p,B.q,B.c,B.r,B.s]
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_cons, List.count_nil]
  ac_rfl

theorem mem {x : α} : x ∈ (List.finRange 7).map B.pt ↔
    x ∈ [B.a,B.b,B.p,B.q] ∨ x ∈ [B.c,B.r,B.s] :=
  B.perm.mem_iff.trans List.mem_append

theorem nodup : ((List.finRange 7).map B.pt).Nodup := by
  apply B.perm.nodup_iff.mpr
  apply List.nodup_append.mpr
  refine ⟨B.first.nodup, B.line.nodup, ?_⟩
  intro x hx y hy he
  exact B.off x hx (he.symm ▸ B.line.mem hy)

theorem active (g : Fin 7) : S.active (B.pt g) := by
  have hx : B.pt g ∈ (List.finRange 7).map B.pt :=
    List.mem_map.mpr ⟨g, List.mem_finRange _, rfl⟩
  exact (B.mem.mp hx).elim (B.first.active _) (B.line.active _)

theorem disjoint (C : S.Block T U)
    (hd : ∀ x ∈ [B.a,B.b,B.c], x ∉ [C.a,C.b,C.c]) :
    ∀ x ∈ (List.finRange 7).map B.pt, x ∉ (List.finRange 7).map C.pt := by
  have hc : B.c ∉ [C.c,C.r,C.s] := by
    have := hd B.c (by simp)
    have := B.first.old.third
    have := C.r_out
    have := C.s_out
    simp only [List.mem_cons, List.not_mem_nil] at *
    grind
  have hs := B.line.separate C.line C.line.first hc
  intro x hx hx'
  rcases B.mem.mp hx with ht | ht <;> rcases C.mem.mp hx' with hu | hu
  · exact B.first.disjoint C.first hd x ht hu
  · exact B.off x ht (C.line.mem hu)
  · exact C.off x hu (B.line.mem ht)
  · have := C.first.old.third
    have := B.r_out
    have := B.s_out
    specialize hs x
    simp only [List.mem_cons, List.not_mem_nil] at ht hu hc hs
    grind

end Block

/-- The oriented blocks for a fixed pair of leading lists. -/
structure Blocks (S : System α k) (T U : List α) where
  B : Fin k → S.Block T U
  sep : ∀ i j, i ≠ j → ∀ x ∈ [(B i).a,(B i).b,(B i).c], x ∉ [(B j).a,(B j).b,(B j).c]

theorem blocks_of_lead (hT : S.lead T) : ∃ U, Nonempty (S.Blocks T U) := by
  obtain ⟨M⟩ := moves_of_lead hT
  obtain ⟨U, hu, hoff⟩ := M.select
  have hex : ∀ i, ∃ B : S.Block T U, B.a = M.a i ∧ B.b = M.b i ∧ B.c = M.c i :=
    fun i => (M.move i).complete hu (fun x hx h => hoff x h (M.subset i hx))
  obtain ⟨B, h⟩ := Classical.axiomOfChoice hex
  refine ⟨U, ⟨⟨B, ?_⟩⟩⟩
  intro i j hij
  rw [(h i).1, (h i).2.1, (h i).2.2, (h j).1, (h j).2.1, (h j).2.2]
  exact M.sep i j hij

namespace Blocks

variable (A : S.Blocks T U)

def f (i : Fin k) : Fin 7 → α := (A.B i).pt

def all : List α := (List.finRange k).flatMap fun i => (List.finRange 7).map (A.f i)

theorem mem_all {x : α} : x ∈ A.all ↔ ∃ i j, A.f i j = x := by
  simp [all]

theorem nodup : A.all.Nodup :=
  flat_nodup (fun i => (A.B i).nodup) fun i j h =>
    (A.B i).disjoint (A.B j) (A.sep i j h)

theorem inj (i : Fin k) (j : Fin 7) (i' : Fin k) (j' : Fin 7)
    (he : A.f i j = A.f i' j') : i = i' ∧ j = j' := flat_inj (f := A.f) A.nodup he

theorem active (i : Fin k) (j : Fin 7) : S.active (A.f i j) := (A.B i).active j

theorem cover (x : α) : S.active x ↔ ∃ i j, A.f i j = x := by
  constructor
  · intro hx
    apply A.mem_all.mp
    apply Classical.byContradiction
    intro h
    have hn := List.nodup_cons.mpr ⟨h, A.nodup⟩
    have hb := S.bound _ hn (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · obtain ⟨i, j, rfl⟩ := A.mem_all.mp hy'
        exact A.active i j)
    have he : A.all.length = 7 * k := flat_length fun _ => by simp
    rw [List.length_cons, he] at hb
    omega
  · rintro ⟨i, j, rfl⟩
    exact A.active i j

end Blocks
end FJ.Lattices.LongShadows.IntLattice.Fano.System
