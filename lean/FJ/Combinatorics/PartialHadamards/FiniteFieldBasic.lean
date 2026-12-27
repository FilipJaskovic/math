import FJ.Lattices.LongShadows.Modular

/-!
# Field operations for the affine plane

We keep the field operations explicit because an enumeration by `Fin r`
need not carry the usual modular arithmetic on that type.
-/
namespace FJ.Combinatorics.PartialHadamards

/-- A field structure on the given set. Inverses are uniquely determined
by the operations, with the convention that zero has inverse zero. -/
structure FieldOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  exists_inv : ∀ a, a ≠ zero → ∃ b, mul a b = one

namespace FieldOps

variable {α β γ : Type} (F : FieldOps α) {a b c : α}

instance : Std.Associative F.add := ⟨F.add_assoc⟩
instance : Std.Commutative F.add := ⟨F.add_comm⟩
instance : Std.Associative F.mul := ⟨F.mul_assoc⟩
instance : Std.Commutative F.mul := ⟨F.mul_comm⟩

theorem zero_add (a : α) : F.add F.zero a = a := by rw [F.add_comm, F.add_zero]

theorem neg_add_cancel (a : α) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem add_left_comm (a b c : α) : F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a, F.add_assoc]

theorem add_right_comm (a b c : α) : F.add (F.add a b) c = F.add (F.add a c) b := by
  rw [F.add_assoc, F.add_comm b, F.add_assoc]

theorem add_left_cancel (h : F.add a b = F.add a c) : b = c := by
  have hh := congrArg (F.add (F.neg a)) h
  simpa only [← F.add_assoc, F.neg_add_cancel, F.zero_add] using hh

theorem add_right_cancel (h : F.add b a = F.add c a) : b = c := by
  rw [F.add_comm b, F.add_comm c] at h
  exact F.add_left_cancel h

theorem neg_zero : F.neg F.zero = F.zero :=
  (F.zero_add _).symm.trans (F.add_neg_cancel _)

theorem neg_neg (a : α) : F.neg (F.neg a) = a :=
  F.add_left_cancel ((F.add_neg_cancel _).trans (F.neg_add_cancel _).symm)

theorem neg_add (a b : α) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply F.add_left_cancel (a := F.add a b)
  rw [F.add_neg_cancel, F.add_assoc, F.add_left_comm b, F.add_neg_cancel, F.add_zero,
    F.add_neg_cancel]

theorem add_neg_cancel_right (a b : α) : F.add (F.add a b) (F.neg b) = a := by
  rw [F.add_assoc, F.add_neg_cancel, F.add_zero]

theorem add_neg_cancel_left (a b : α) : F.add a (F.add (F.neg a) b) = b := by
  rw [← F.add_assoc, F.add_neg_cancel, F.zero_add]

def sub (a b : α) := F.add a (F.neg b)

theorem sub_self (a : α) : F.sub a a = F.zero := F.add_neg_cancel _

theorem sub_zero (a : α) : F.sub a F.zero = a := by rw [sub, F.neg_zero, F.add_zero]

theorem zero_sub (a : α) : F.sub F.zero a = F.neg a := F.zero_add _

theorem sub_add_cancel (a b : α) : F.add (F.sub a b) b = a := by
  rw [sub, F.add_assoc, F.neg_add_cancel, F.add_zero]

theorem add_sub_cancel (a b : α) : F.sub (F.add a b) b = a :=
  F.add_neg_cancel_right _ _

theorem sub_eq_iff_eq_add : F.sub a b = c ↔ a = F.add c b := by
  constructor
  · intro h; rw [← h, F.sub_add_cancel]
  · intro h; rw [h, F.add_sub_cancel]

theorem eq_sub_iff_add_eq : a = F.sub b c ↔ F.add a c = b := by
  rw [eq_comm, F.sub_eq_iff_eq_add, eq_comm]

theorem sub_eq_zero_iff : F.sub a b = F.zero ↔ a = b := by
  rw [F.sub_eq_iff_eq_add, F.zero_add]

theorem sub_eq_sub_iff_add_eq_add {d : α} :
    F.sub a b = F.sub c d ↔ F.add a d = F.add b c := by
  rw [F.sub_eq_iff_eq_add]
  constructor
  · intro h; rw [h, F.add_comm (F.sub c d), F.add_assoc, F.sub_add_cancel]
  · intro h
    apply F.add_right_cancel (a := d)
    rw [h, F.add_comm (F.sub c d), F.add_assoc, F.sub_add_cancel]

theorem sub_add (a b c : α) : F.sub a (F.add b c) = F.sub (F.sub a b) c := by
  rw [sub, F.neg_add, ← F.add_assoc]; rfl

theorem one_mul (a : α) : F.mul F.one a = a := by rw [F.mul_comm, F.mul_one]

theorem mul_left_comm (a b c : α) : F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a, F.mul_assoc]

theorem mul_right_comm (a b c : α) : F.mul (F.mul a b) c = F.mul (F.mul a c) b := by
  rw [F.mul_assoc, F.mul_comm b, F.mul_assoc]

theorem add_mul (a b c : α) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c, F.mul_comm c]

theorem mul_zero (a : α) : F.mul a F.zero = F.zero := by
  apply F.add_left_cancel (a := F.mul a F.zero)
  rw [← F.mul_add, F.add_zero, F.add_zero]

theorem zero_mul (a : α) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem mul_neg (a b : α) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b)
  rw [← F.mul_add, F.add_neg_cancel, F.mul_zero, F.add_neg_cancel]

theorem neg_mul (a b : α) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem mul_sub (a b c : α) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [sub, F.mul_add, F.mul_neg]; rfl

theorem sub_mul (a b c : α) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [sub, F.add_mul, F.neg_mul]; rfl

noncomputable def inv (a : α) : α := by
  classical
  exact if h : a = F.zero then F.zero else Classical.choose (F.exists_inv a h)

theorem inv_zero : F.inv F.zero = F.zero := by simp [inv]

theorem mul_inv_cancel (h : a ≠ F.zero) : F.mul a (F.inv a) = F.one := by
  rw [inv, dif_neg h]
  exact Classical.choose_spec (F.exists_inv _ h)

theorem inv_mul_cancel (h : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel h]

theorem mul_left_cancel (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have hh := congrArg (F.mul (F.inv a)) h
  simpa only [← F.mul_assoc, F.inv_mul_cancel ha, F.one_mul] using hh

theorem mul_right_cancel (ha : a ≠ F.zero) (h : F.mul b a = F.mul c a) : b = c := by
  rw [F.mul_comm b, F.mul_comm c] at h
  exact F.mul_left_cancel ha h

theorem mul_eq_zero_iff : F.mul a b = F.zero ↔ a = F.zero ∨ b = F.zero := by
  constructor
  · intro h
    by_cases ha : a = F.zero
    · exact .inl ha
    · exact .inr (F.mul_left_cancel ha (h.trans (F.mul_zero _).symm))
  · rintro (rfl | rfl)
    · exact F.zero_mul _
    · exact F.mul_zero _

noncomputable def div (a b : α) := F.mul a (F.inv b)

theorem div_mul_cancel (a : α) (hb : b ≠ F.zero) : F.mul (F.div a b) b = a := by
  rw [div, F.mul_assoc, F.inv_mul_cancel hb, F.mul_one]

theorem mul_div_cancel (a : α) (hb : b ≠ F.zero) : F.mul b (F.div a b) = a := by
  rw [F.mul_comm, F.div_mul_cancel _ hb]

/-- Two affine functions with different slopes agree at a unique input. -/
theorem solve (h : a ≠ b) (c d : α) :
    ∃ x, F.add (F.mul a x) c = F.add (F.mul b x) d ∧
      ∀ y, F.add (F.mul a y) c = F.add (F.mul b y) d → y = x := by
  have hn : F.sub a b ≠ F.zero := fun he => h (F.sub_eq_zero_iff.mp he)
  have he (x : α) :
      F.add (F.mul a x) c = F.add (F.mul b x) d ↔ F.mul (F.sub a b) x = F.sub d c := by
    rw [F.sub_mul, F.sub_eq_sub_iff_add_eq_add]
  have hw := F.mul_div_cancel (F.sub d c) hn
  exact ⟨_, (he _).mpr hw, fun y hy => F.mul_left_cancel hn (((he y).mp hy).trans hw.symm)⟩

/-- A homomorphism taking one to one between two fields. -/
structure Hom (G : FieldOps β) where
  map : α → β
  zero : map F.zero = G.zero
  one : map F.one = G.one
  add : ∀ a b, map (F.add a b) = G.add (map a) (map b)
  mul : ∀ a b, map (F.mul a b) = G.mul (map a) (map b)

namespace Hom

variable {F : FieldOps α} {G : FieldOps β} {K : FieldOps γ}

def id (F : FieldOps α) : F.Hom F :=
  ⟨fun x => x, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def comp (g : G.Hom K) (f : F.Hom G) : F.Hom K where
  map := fun x => g.map (f.map x)
  zero := by rw [f.zero, g.zero]
  one := by rw [f.one, g.one]
  add a b := by rw [f.add, g.add]
  mul a b := by rw [f.mul, g.mul]

theorem neg (f : F.Hom G) (a : α) : f.map (F.neg a) = G.neg (f.map a) := by
  apply G.add_left_cancel (a := f.map a)
  rw [← f.add, F.add_neg_cancel, f.zero, G.add_neg_cancel]

theorem sub (f : F.Hom G) (a b : α) :
    f.map (F.sub a b) = G.sub (f.map a) (f.map b) := by
  rw [FieldOps.sub, f.add, f.neg]; rfl

theorem injective (f : F.Hom G) (h : f.map a = f.map b) : a = b := by
  apply Classical.byContradiction
  intro hn
  have hne : F.sub a b ≠ F.zero := fun he => hn (F.sub_eq_zero_iff.mp he)
  have eq := congrArg f.map (F.mul_inv_cancel hne)
  rw [f.mul, f.sub, h, G.sub_self, G.zero_mul, f.one] at eq
  exact G.zero_ne_one eq

end Hom
end FieldOps
end FJ.Combinatorics.PartialHadamards
