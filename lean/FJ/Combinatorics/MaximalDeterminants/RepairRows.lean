import FJ.Combinatorics.MaximalDeterminants.EntryChanges

/-! Turning the rowwise conclusions into a single Hadamard matrix. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] {I K T : List α} {J : List β}
  {H M : Matrix α β} {n a b : Rat} {i k : α} {x y : β → Rat}

theorem Hadamard.perm (p : Hadamard I J H) (q : I.Perm T) : Hadamard T J H :=
  ⟨fun _ hi => p.1 _ (q.symm.subset hi),fun _ hi _ hk =>
    p.2 _ (q.symm.subset hi) _ (q.symm.subset hk)⟩

theorem Hadamard.same_rows (p : Hadamard T J H) (e : ∀ t ∈ T, M t = H t) : Hadamard T J M := by
  refine ⟨fun t ht => by rw [e t ht]; exact p.1 t ht,?_⟩
  intro i hi k hk
  rw [gram_at,e i hi,e k hk,← gram_at,p.2 i hi k hk]

theorem Hadamard.insert_row (p : Hadamard T J M) (d : i ∉ T)
    (u : ∀ j ∈ J, Sign (M i j)) (v : ∀ k ∈ T, dot J (M i) (M k) = 0) : Hadamard (i::T) J M := by
  have s : Signs M (i::T) J := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|r
    · exact u
    exact p.1 k r
  refine ⟨s,?_⟩
  intro a ha b hb
  by_cases q : a = b
  · subst b; rw [s.diag ha,δ_self,Rat.mul_one]
  rw [δ_zero q,Rat.mul_zero]
  rcases List.mem_cons.mp ha with rfl|r
  · exact v b ((List.mem_cons.mp hb).resolve_left (Ne.symm q))
  rcases List.mem_cons.mp hb with rfl|t
  · rw [gram_symm]; exact v _ r
  rw [p.2 _ r _ t,δ_zero q,Rat.mul_zero]

theorem Hadamard.insert_signed (p : Hadamard T J M) (d : i ∉ T)
    (u : Perpendicular T J H x) (q : ∀ t ∈ T, M t = H t)
    (s : Sign a) (v : ∀ j ∈ J, M i j = a*x j) : Hadamard (i::T) J M := by
  apply p.insert_row d (fun j hj => by rw [v j hj]; exact s.mul (u.1 j hj))
  intro k hk
  rw [q k hk,dot_congr v (fun _ _ => rfl),dot_smul,dot_comm,u.2 k hk,Rat.mul_zero]

variable [DecidableEq β]

namespace Band

theorem Split.repair_one (t : Split I J H [i] T) (g : Shape I J H n) (h : High I J H n)
    (r : Hadamard T J H) : WithinTwo I J H := by
  have v := t.perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil,g.equal] at v
  obtain ⟨x,u⟩ := r.complete_one (t.nodup g).2.1 g.cols (by omega)
  obtain ⟨j,hj,s,a,f⟩ := t.completion_one g h (i := i) (by simp) rfl r u
  have d := (t.nodup g).2.2 i (by simp)
  have w (k : α) (hk : k ∈ T) : flip H i j k = H k := flip_else H j (by grind)
  have b := (r.same_rows w).insert_signed d u w a (by rw [flip_row]; exact f)
  exact .one (t.left (by simp : i ∈ [i])) hj (b.perm t.perm)

theorem Split.repair_pair (t : Split I J H [i,k] T) (g : Shape I J H n)
    (r : Hadamard T J H) (u : Perpendicular T J H x) (v : Perpendicular T J H y)
    (e : dot J x y = 0) (p : Near J x (H i)) (q : Near J y (H k)) :
    WithinTwo I J H := by
  obtain ⟨j,hj,a,sa,f⟩ := p
  obtain ⟨l,hl,b,sb,z⟩ := q
  let M := flip (flip H i j) k l
  obtain ⟨w,_,d⟩ := t.nodup g
  have o : i ≠ k := by simpa using w
  have i₁ := d i (by simp)
  have k₁ := d k (by simp)
  have s (a : α) (ha : a ∈ T) : M a = H a := by
    unfold M; rw [flip_else _ _ (show k ≠ a by grind),flip_else _ _ (show i ≠ a by grind)]
  have fi (c : β) (hc : c ∈ J) : M i c = a*x c := by
    unfold M; rw [flip_else _ _ (Ne.symm o),flip_row,f c hc]
  have fk (c : β) (hc : c ∈ J) : M k c = b*y c := by
    unfold M; rw [flip_row,flip_else _ _ o,z c hc]
  have b₁ := (r.same_rows s).insert_signed k₁ v s sb fk
  have a₁ : Hadamard (i::k::T) J M := by
    apply b₁.insert_row (by simp [o,i₁]) (fun c hc => by rw [fi c hc]; exact sa.mul (u.1 _ hc))
    intro a₀ ha₀
    rcases List.mem_cons.mp ha₀ with rfl|ha₀
    · rw [dot_congr fi fk,dot_smul,dot_comm,dot_smul,dot_comm J y x,e]; grind
    rw [s a₀ ha₀,dot_congr fi (fun _ _ => rfl),dot_smul,dot_comm,u.2 a₀ ha₀,Rat.mul_zero]
  exact .two (t.left (by simp : i ∈ [i,k])) (t.left (by simp : k ∈ [i,k]))
    hj hl (by grind) (a₁.perm t.perm)

theorem Split.repair_two (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n)
    (k : K.length = 2) : WithinTwo I J H := by
  obtain ⟨i,r,rfl⟩ : ∃ i r, K = [i,r] := by
    cases K with
    | nil => simp at k
    | cons i K =>
      obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp (show K.length = 1 by simpa using k)
      exact ⟨i,r,rfl⟩
  have a := t.two_orthogonal g h k
  have w := t.perm.length_eq
  rw [List.length_append,g.equal] at w
  obtain ⟨x,y,u,v,e⟩ := a.complete_two (t.nodup g).2.1 g.cols (by omega) (by have := g.four; omega)
  have hi : i ∈ [i,r] := by simp
  have hr : r ∈ [i,r] := by simp
  have d : i ≠ r := by simpa using (t.nodup g).1
  rcases t.completion_two g h hi k u v e with f|f <;>
    rcases t.completion_two g h hr k u v e with z|z
  · exact False.elim (g.collision h (t.left hi) (t.left hr) d u.1 f z)
  · exact t.repair_pair g a u v e f z
  · exact t.repair_pair g a v u ((dot_comm J y x).trans e) f z
  exact False.elim (g.collision h (t.left hi) (t.left hr) d v.1 f z)

end Band
end FJ.MaxDet
