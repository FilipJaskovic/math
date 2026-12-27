import FJ.Combinatorics.MaximalDeterminants.Doubling

/-! Paired rows and the repeated columns in a normalized doubling. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] [DecidableEq β] {I : List α} {J : List β}
  {B : Matrix α α}

theorem Skew.pullback (h : Skew I B) {f : β → α} (inj : ∀ i j, f i = f j → i = j)
    (pm : (J.map f).Perm I) :
    Skew J (fun i j => B (f i) (f j)) := by
  have v (i : β) (hi : i ∈ J) : f i ∈ I := pm.subset (List.mem_map.mpr ⟨i,hi,rfl⟩)
  refine ⟨fun i hi j hj => h.skew _ (v _ hi) _ (v _ hj),
    fun i hi j hj n => h.off _ (v i hi) _ (v j hj) (fun t => n (inj _ _ t)),?_⟩
  intro i hi j hj
  have g := h.gramEq _ (v i hi) _ (v j hj)
  have l := pm.length_eq
  rw [List.length_map] at l
  have t : δ (f i) (f j) = δ i j := by unfold δ; grind
  unfold gram mm transpose at g
  rw [← total_perm pm,total_map,t,← l] at g
  exact g

namespace Design

omit [DecidableEq α] in
theorem identify_inj (i j : Option (Option (α × Bool))) (e : identify i = identify j) :
    i = j := by
  rcases i with _|(_|⟨a,u⟩) <;> rcases j with _|(_|⟨b,v⟩) <;> simp_all [identify]

omit [DecidableEq α] in
theorem double_unique (d : I.Nodup) : (doubled I).Nodup :=
  extend_unique (pairs_nodup d (by simp [bits]))

omit [DecidableEq α] in
theorem identify_perm (d : I.Nodup) :
    ((extend (doubled I)).map identify).Perm (pairs (extend I) bits) := by
  refine perm_of_len (nodup_map identify_inj (extend_unique (double_unique d))) ?_ ?_
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    rcases k with _|(_|⟨a,_|_⟩) <;> simp_all [identify,doubled,bits]
  simp [doubled,bits]; omega

omit [DecidableEq α] in
theorem double_size (I : List α) : (doubled I).length = I.length*2+1 := by
  simp [doubled,bits]

theorem doubled_skew (h : SkewCore I B) (d : I.Nodup) :
    SkewCore (doubled I) (doubleCore B) := by
  have g := (skew_double (core_skew h) (extend_unique d)).pullback identify_inj (identify_perm d)
  have t : ∀ i ∈ extend (doubled I), Sign (normalizeSign i) := by
    rintro (_|(_|⟨a,_|_⟩)) _ <;> simp [normalizeSign,pm,Sign]
  have e : Skew (extend (doubled I)) (complete (doubleCore B)) := by
    rw [show complete (doubleCore B) = _ from funext (fun i => funext (normalized_double B i))]
    exact g.conjugate t
  exact skew_core e (fun _ _ => rfl)

theorem row_pair (h : SkewCore I B) {i : α} (hi : i ∈ I) {j : Option (α × Bool)}
    (hj : j ∈ doubled I) :
    signCore (doubleCore B) (some (i,false)) j * signCore (doubleCore B) (some (i,true)) j =
      signCore (doubleCore B) none j := by
  rcases j with _|⟨k,_|_⟩
  · simp [signCore,doubleCore,pm,δ]; grind
  all_goals
    have hk : k ∈ I := (mem_pairs.mp (vertex_mem.mp hj)).1
    by_cases q : i = k
    · subst k
      simp [signCore,doubleCore,squareStep,signedTwo,turn,pm,δ,skew_diag h hi]; grind
    · have := (h.off i hi k hk q).square
      simp [signCore,doubleCore,squareStep,signedTwo,turn,pm,δ,q]; grind

theorem repeated_column (h : SkewCore I B) {j : α} (hj : j ∈ I) {i : α} (hi : i ∈ I)
    (t : Bool) :
    signCore (doubleCore B) (some (i,t)) (some (j,true)) = signCore B j i := by
  have e := h.skew i hi j hj
  cases t <;> simp [signCore,doubleCore,squareStep,turn,pm,signedTwo,δ,eq_comm] <;> grind

theorem column_pair (h : SkewCore I B) (d : I.Nodup) {i : α} (hi : i ∈ I)
    {j : Option (Option (α × Bool) × Bool)} (hj : j ∈ doubled (doubled I)) :
    let A := signCore (doubleCore (doubleCore B))
    A j (some (some (i,false),true)) * A j (some (some (i,true),true)) =
      A j (some (none,true)) := by
  rcases j with _|⟨j,t⟩
  · simp [signCore,doubleCore,pm,δ]; grind
  have q := (mem_pairs.mp (vertex_mem.mp hj)).1
  have e (u : Bool) : some (i,u) ∈ doubled I := by simp [doubled,bits,hi]
  have p := doubled_skew h d
  dsimp only
  rw [repeated_column p (e false) q,repeated_column p (e true) q,
    repeated_column p (star_mem _) q,row_pair h hi q]

end Design
end FJ.MaxDet
