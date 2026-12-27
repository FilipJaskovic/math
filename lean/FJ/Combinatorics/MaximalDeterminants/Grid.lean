import FJ.Combinatorics.MaximalDeterminants.MaskedCube

/-! A common submatrix of two arrays. On its active rectangle each bit
controls a product of one function of the row and one of the column. -/

namespace FJ.MaxDet.Recovery

structure Grid (α β γ η : Type) where
  I : List α
  J : List β
  A : List α
  B : List β
  row : α → γ
  col : β → η
  G : List γ
  K : List η
  U : List α
  V : List β
  cells : List (γ × η)
  left : Matrix α η
  right : Matrix γ β
  S : Bits → Matrix α β
  H : Bits → Matrix α β

variable {α β γ η : Type}

namespace Grid

variable (q : Grid α β γ η)

def n := q.I.length
def N := q.A.length
def count := q.cells.length
def cutoff := (q.n : Rat)+((q.N : Rat)-q.n)/2
def gap := ((q.N : Rat)-q.n)/4

def turn : Grid β α η γ :=
  ⟨q.J,q.I,q.B,q.A,q.col,q.row,q.K,q.G,q.V,q.U,q.cells.map Prod.swap,
    transpose q.right,transpose q.left,fun x => transpose (q.S x),fun x => transpose (q.H x)⟩

variable [DecidableEq γ] [DecidableEq η]

def pattern (x : Bits) (i : α) (j : β) :=
  q.left i (q.col j)*q.right (q.row i) j*readSign q.cells x (q.row i,q.col j)

structure Common (w : Rat) : Prop where
  subI : q.I ⊆ q.A
  subJ : q.J ⊆ q.B
  insideI : ∀ i ∈ q.A, i ∉ q.U → i ∈ q.I
  insideJ : ∀ j ∈ q.B, j ∉ q.V → j ∈ q.J
  coverI : 500*q.U.length ≤ q.n
  coverJ : 500*q.V.length ≤ q.n
  rows : Groups q.I q.G q.row w
  cols : Groups q.J q.K q.col w
  size : q.count ≤ 2*q.n
  included : ∀ i ∈ q.A, i ∉ q.U → ∀ j ∈ q.B, j ∉ q.V → (q.row i,q.col j) ∈ q.cells
  same : ∀ x : Bits, x.length = q.count → ∀ i ∈ q.A, i ∉ q.U → ∀ j ∈ q.B, j ∉ q.V →
    q.H x i j = q.pattern x i j ∧ q.S x i j = q.pattern x i j
  fixed : ∀ x y : Bits, x.length = q.count → y.length = q.count →
    ∀ i ∈ q.A, ∀ j ∈ q.B, (i ∈ q.U ∨ j ∈ q.V) →
      q.H x i j = q.H y i j ∧ q.S x i j = q.S y i j

structure Valid [DecidableEq α] (w b : Rat) : Prop extends q.Common w where
  da : q.A.Nodup
  db : q.B.Nodup
  square : q.I.length = q.J.length
  full : q.A.length = q.B.length
  mul4 : q.n%4 = 0
  above : q.n < q.N
  orth : ∀ x : Bits, x.length = q.count → Orthogonal q.A q.B (q.H x) q.N
  approx : ∀ x : Bits, x.length = q.count → Ambient q.I q.J (q.S x) q.n b

theorem read_swap (D : List (γ × η)) (x : Bits) (i : γ) (j : η) :
    readSign (D.map Prod.swap) x (j,i) = readSign D x (i,j) := by
  induction D generalizing x with
  | nil => simp [readSign]
  | cons p D ih =>
    obtain ⟨a,b⟩ := p
    cases x <;> simp [readSign,ih,and_comm]

theorem turn_pattern (x : Bits) (i : α) (j : β) :
    q.turn.pattern x j i = q.pattern x i j := by
  simp only [turn,pattern,transpose,read_swap]; grind

variable {q} {w b : Rat} [DecidableEq α] [DecidableEq β]

theorem Valid.transposed (g : q.Valid w b) : q.turn.Valid w b := by
  have t : q.turn.count = q.count := List.length_map Prod.swap
  have n : q.turn.n = q.n := g.square.symm
  have a : q.turn.N = q.N := g.full.symm
  have o : 0 < (q.N : Rat) := Rat.natCast_pos.mpr (by have := g.above; omega)
  refine ⟨⟨g.subJ,g.subI,g.insideJ,g.insideI,n ▸ g.coverJ,n ▸ g.coverI,g.cols,g.rows,
      by rw [t,n]; exact g.size,?_,?_,?_⟩,g.db,g.da,g.square.symm,g.full.symm,
      by rw [n]; exact g.mul4,by rw [a,n]; exact g.above,?_,?_⟩
  · intro j hj y i hi x
    exact List.mem_map.mpr ⟨_,g.included i hi x j hj y,rfl⟩
  · intro x hx j hj y i hi z
    rw [q.turn_pattern]
    exact g.same x (hx.trans t) i hi z j hj y
  · intro x y hx hy j hj i hi e
    exact g.fixed x y (hx.trans t) (hy.trans t) i hi j hj e.symm
  · intro x hx; rw [a]; exact (g.orth x (hx.trans t)).transposed g.da g.db g.full (Rat.ne_of_gt o)
  intro x hx
  rw [n]; exact (g.approx x (hx.trans t)).transposed

end Grid
end FJ.MaxDet.Recovery
