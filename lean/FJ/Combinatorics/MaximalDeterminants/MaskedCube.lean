import FJ.Combinatorics.MaximalDeterminants.RecoveryList

/-! Conditional averaging over the signs left unread by a prediction. -/

namespace FJ.MaxDet

variable {α : Type} {D : List α} {i : α} {x y : Bits}

def splice (test : α → Bool) : List α → Bits → Bits → Bits
  | i::D, a::x, b::y => (if test i then a else b)::splice test D x y
  | _, _, _ => []

theorem splice_length (t : α → Bool) (hx : x.length = D.length) (hy : y.length = D.length) :
    (splice t D x y).length = D.length := by
  induction D generalizing x y with
  | nil => simp [splice]
  | cons i D ih =>
    cases x <;> cases y <;> simp_all [splice]

theorem cube_splice (t : α → Bool) (D : List α) (f : Bits → Rat) :
    cube D.length (fun x => cube D.length fun y => f (splice t D x y)) = cube D.length f := by
  induction D generalizing f with
  | nil => rfl
  | cons i D ih =>
    have u := ih (fun z => f (false::z))
    have v := ih (fun z => f (true::z))
    cases h : t i <;>
      simp only [List.length_cons,cube,splice,h,Bool.false_eq_true,↓reduceIte,
        Rat.div_def] <;>
      simp only [show ∀ n f a, cube n (fun x => f x*a) = cube n f*a from
        fun n f a => by rw [show (fun x => f x*a) = (fun x => a*f x) by funext; grind,
          bits_scaled,Rat.mul_comm],cube_add,u,v] <;> grind

variable [DecidableEq α]

def readSign : List α → Bits → α → Rat
  | k::D, b::x, i => if k = i then (if b then 1 else -1) else readSign D x i
  | _, _, _ => 1

theorem read_splice (t : α → Bool) (hx : x.length = D.length) (hy : y.length = D.length) :
    readSign D (splice t D x y) i = if t i then readSign D x i else readSign D y i := by
  induction D generalizing x y with
  | nil => simp [readSign]
  | cons k D ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        rw [splice,readSign,readSign,readSign]
        by_cases f : k = i
        · subst k; cases t i <;> simp
        simp [f,ih hx hy]

theorem read_reverse (h : i ∈ D) (hx : x.length = D.length) :
    readSign D (reverseSigns x) i = -readSign D x i := by
  induction D generalizing x with
  | nil => simp at h
  | cons k D ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      by_cases f : k = i
      · subst k; cases a <;> simp [reverseSigns,readSign] <;> grind
      have u := ih (by grind) (by simpa using hx)
      unfold reverseSigns at *
      simpa [f,readSign] using u

theorem one_coordinate (D : List α) (u z : Bits) (a b : Bool)
    (h : u.length+1+z.length = D.length) :
    ∃ k ∈ D, ∀ i, i ≠ k → readSign D (u++a::z) i = readSign D (u++b::z) i := by
  induction u generalizing D with
  | nil =>
    cases D with
    | nil => simp at h
    | cons i D => exact ⟨i,by simp,fun _ e => by simp [readSign,Ne.symm e]⟩
  | cons c u ih =>
    cases D with
    | nil => simp at h
    | cons i D =>
      obtain ⟨k,v,f⟩ := ih D (by simp at h; omega)
      exact ⟨k,by simp [v],fun j e => by simp [readSign,f j e]⟩

end FJ.MaxDet
