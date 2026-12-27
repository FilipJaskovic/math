import FJ.Lattices.LongShadows.ProjectPivot

/-!
# Active axes and sums of their labels

For comparing leading lists it is convenient to forget their representatives
and keep the projected vectors themselves. A relation is a list of vectors
whose sum belongs to the lattice. Repetition is allowed in a relation.
-/

namespace FJ.Lattices.LongShadows.IntLattice.Blocks

open Classical

variable {n : Nat} {L : IntLattice n} {a w p x : IntVec n}
  {v u : RatVec n} {s t : List (RatVec n)}

def total (s : List (RatVec n)) : RatVec n :=
  fun i => sumListRat (s.map fun v => v i)

def Rel (s : List (RatVec n)) : Prop :=
  ∃ z, ofInt z = total s

theorem total_append (s t : List (RatVec n)) : total (s ++ t) = addRat (total s) (total t) := by
  funext i
  simp only [total, List.map_append, sumListRat_append, addRat]

theorem total_perm (h : s.Perm t) : total s = total t :=
  funext fun i => sumListRat_perm (h.map fun v => v i)

theorem Rel.perm (hs : Rel s) (h : s.Perm t) : Rel t := by
  unfold Rel at *
  rw [← total_perm h]
  exact hs

theorem rel_nil : Rel ([] : List (RatVec n)) :=
  ⟨zeroInt n, ofInt_zero n⟩

theorem Rel.cancel (hs : Rel s) : Rel (s ++ t) ↔ Rel t := by
  obtain ⟨z, hz⟩ := hs
  unfold Rel
  rw [total_append, ← hz]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨subInt y z, ?_⟩
    rw [ofInt_sub, hy]
    funext j
    simp only [subRat, addRat]
    grind
  · rintro ⟨y, hy⟩
    exact ⟨addInt z y, by rw [ofInt_add, hy]⟩

theorem total_dot (L : IntLattice n) (s : List (RatVec n)) (v : RatVec n) :
    L.dotQ (total s) v = sumListRat (s.map fun u => L.dotQ u v) :=
  L.bilin.dot_list_sum_left s (fun u => u) v

theorem dot_total (L : IntLattice n) (v : RatVec n) (s : List (RatVec n)) :
    L.dotQ v (total s) = sumListRat (s.map fun u => L.dotQ v u) :=
  L.bilin.dot_list_sum_right s v (fun u => u)

/-- A form supplied by an external part, represented by its projection. -/
def Form (L : IntLattice n) (a w : IntVec n) (v : RatVec n) : Prop :=
  ∃ p, L.FirstLayer a w p ∧ L.projU w (ofInt p) = v

def product (L : IntLattice n) (s : List (RatVec n)) (x : IntVec n) : Rat :=
  (s.map fun v => L.dotQ v (ofInt x)).prod

noncomputable def moment (L : IntLattice n) (w : IntVec n) (s : List (RatVec n)) : Rat :=
  sumListRat ((L.shortestLifts w).map fun x => L.ordinarySign w x * product L s x)

/-- A leading product specified without the auxiliary matching data. -/
structure Lead (L : IntLattice n) (a w : IntVec n) (s : List (RatVec n)) : Prop where
  length_eq : s.length = L.sigma w
  form : ∀ v ∈ s, Form L a w v
  moment_ne : moment L w s ≠ 0

def Active (L : IntLattice n) (a w : IntVec n) (v : RatVec n) : Prop :=
  ∃ s, Lead L a w s ∧ v ∈ s

theorem Active.form (h : Active L a w v) : Form L a w v := by
  obtain ⟨s, hs, hv⟩ := h
  exact hs.form _ hv

theorem Lead.active (hs : Lead L a w s) (hv : v ∈ s) : Active L a w v :=
  ⟨s, hs, hv⟩

theorem product_perm (L : IntLattice n) (x : IntVec n) (h : s.Perm t) :
    product L s x = product L t x := by
  unfold product
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap _ _ _ =>
    simp only [List.map_cons, List.prod_cons]
    grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Lead.perm (hs : Lead L a w s) (h : s.Perm t) : Lead L a w t := by
  refine ⟨h.length_eq.symm.trans hs.length_eq, fun v hv => hs.form v (h.mem_iff.mpr hv), ?_⟩
  have he : moment L w s = moment L w t :=
    sumListRat_map_congr _ fun x _ => congrArg (L.ordinarySign w x * ·) (product_perm L x h)
  exact he ▸ hs.moment_ne

theorem Form.mem (h : Form L a w v) : L.U w v := by
  obtain ⟨p, _, rfl⟩ := h
  exact L.projU_mem _ _

theorem Form.dot_w (h : Form L a w v) : L.dotQ v (ofInt w) = 1 := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [L.projU_dot _ (L.U_self w), L.dotQ_ofInt, hp.2]
  rfl

theorem Form.sign (h : Form L a w v) (ha : L.ExternalFor a w)
    (hx : x ∈ L.shortestLifts w) : L.dotQ v (ofInt x) = 1 ∨ L.dotQ v (ofInt x) = -1 := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [L.projU_dot _ (L.U_of_lift hx), L.dotQ_ofInt]
  rcases hp.sign ha hx with he | he <;> simp [he]

theorem Form.bit (h : Form L a w v) (ha : L.ExternalFor a w) (hp : L.IsPart w p) :
    L.dotQ v (ofInt p) = 0 ∨ L.dotQ v (ofInt p) = 1 := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [L.projU_dot _ (L.U_of_part hp), L.dotQ_ofInt]
  rcases hq.part_dot ha hp with he | he <;> simp [he]

theorem norm_sub (L : IntLattice n) (x y : RatVec n) :
    L.normQ (subRat x y) = L.normQ x - 2 * L.dotQ x y + L.normQ y :=
  L.bilin.qform_sub x y

theorem norm_nonneg (L : IntLattice n) (x : RatVec n) : 0 ≤ L.normQ x :=
  L.bilin.qform_nonneg x

theorem norm_cast (L : IntLattice n) (p : IntVec n) :
    L.normQ (ofInt p) = (L.normNat p : Rat) := by
  rw [L.normQ_ofInt, ← L.normNat_cast, Rat.intCast_natCast]

/-- Consequences of the doubled axes and the two matching first layers. -/
structure Geometry (L : IntLattice n) (a w : IntVec n) : Prop where
  ha : L.ExternalFor a w
  double : ∀ v, Active L a w v → ∃ z, ofInt z = smulRat 2 v
  orth : ∀ u v, Form L a w u → Active L a w v → L.dotQ u v = if u = v then 1 else 0

/-- Distinct active axes to which the orthogonal projection applies. -/
structure Axes (L : IntLattice n) (a w : IntVec n) (s : List (RatVec n)) : Prop where
  nodup : s.Nodup
  active : ∀ v ∈ s, Active L a w v

theorem Axes.filter (hs : Axes L a w s) (f : RatVec n → Bool) : Axes L a w (s.filter f) :=
  ⟨hs.nodup.filter _, fun v hv => hs.active v (List.mem_filter.mp hv).1⟩

theorem Axes.total_dot_w (hs : Axes L a w s) :
    L.dotQ (total s) (ofInt w) = (s.length : Rat) := by
  rw [total_dot, sumListRat_map_congr _ (g := fun _ => 1)
    (fun v hv => (hs.active v hv).form.dot_w), sumListRat_map_const, Rat.mul_one]

namespace Geometry

variable (G : Geometry L a w)

include G

theorem rel_double (hv : Active L a w v) : Rel [v, v] := by
  obtain ⟨z, hz⟩ := G.double v hv
  refine ⟨z, ?_⟩
  rw [hz]
  funext j
  simp only [smulRat, total, List.map_cons, List.map_nil, sumListRat_cons, sumListRat_nil]
  grind

theorem coord_total (hs : Axes L a w s) (hv : Form L a w v) :
    L.dotQ v (total s) = if v ∈ s then 1 else 0 := by
  rw [dot_total, sumListRat_map_congr s
    (g := fun u => if v = u then 1 else 0) (fun u hu => G.orth v u hv (hs.active u hu))]
  exact sumListRat_map_single_eq s hs.nodup v (fun _ => 1)

theorem norm_total (hs : Axes L a w s) :
    L.normQ (total s) = (s.length : Rat) := by
  change L.dotQ (total s) (total s) = _
  rw [total_dot, sumListRat_map_congr s (g := fun _ => 1) (fun v hv => by
    rw [G.coord_total hs (hs.active v hv).form, if_pos hv]), sumListRat_map_const, Rat.mul_one]

theorem norm_remaining (hs : Axes L a w s) :
    L.normQ (subRat (ofInt w) (total s)) = (L.normNat w : Rat) - (s.length : Rat) := by
  rw [norm_sub, norm_cast, G.norm_total hs, L.dotQ_comm, hs.total_dot_w]
  grind

theorem bound (hs : Axes L a w s) : s.length ≤ L.normNat w := by
  have h := norm_nonneg L (subRat (ofInt w) (total s))
  rw [G.norm_remaining hs] at h
  apply Rat.natCast_le_natCast.mp
  grind

theorem full (hs : Axes L a w s) (he : s.length = L.normNat w) : ofInt w = total s := by
  have hn := G.norm_remaining hs
  rw [he, Rat.sub_self] at hn
  have hz := (L.bilin.qform_eq_zero_iff _).mp hn
  funext j
  have hj : ofInt w j - total s j = 0 := congrFun hz j
  grind

end Geometry
end FJ.Lattices.LongShadows.IntLattice.Blocks
