import FJ.Combinatorics.MaximalDeterminants.SparseMessage

/-! A finite list of guesses. Neither deletion set is among the data. -/

namespace FJ.MaxDet.Recovery

structure Guess (α β γ : Type) where
  r : Nat
  chosen : List γ
  batches : List (List α)
  data : List (Option ((α × β) × Rat))

variable {α β γ : Type} {I : List α} {J : List β} {G : List γ}
  {a h M : Nat} {f : β → γ} {y : Guess α β γ}

def messages (I : List α) (J : List β) (G : List γ) (a h M : Nat) :=
  (pairs (List.range (I.length+1)) (pairs (subsets G)
    (pairs (words (words I a) h) (words (symbols (pairs I J) M) M)))).map
    (fun p => Guess.mk p.1 p.2.1 p.2.2.1 p.2.2.2)

def messageCount (n g a h M : Nat) :=
  (n+1)*(2^g*((n^a)^h*(n*n*(2*(M+1))+1)^M))

theorem messages_length (I : List α) (J : List β) (G : List γ) (a h M : Nat)
    (l : I.length = J.length) :
    (messages I J G a h M).length = messageCount I.length G.length a h M := by
  simp [messages,messageCount,l]

theorem mem_messages : y ∈ messages I J G a h M ↔
    y.r ≤ I.length ∧ y.chosen ∈ subsets G ∧ y.batches ∈ words (words I a) h ∧
    y.data ∈ words (symbols (pairs I J) M) M := by
  constructor
  · intro p
    obtain ⟨⟨r,v,d,b⟩,t,rfl⟩ := List.mem_map.mp p
    simpa [Nat.lt_succ_iff] using t
  rintro ⟨l,c,u,v⟩
  exact List.mem_map.mpr ⟨(y.r,y.chosen,y.batches,y.data),
    mem_pairs.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le l),mem_pairs.mpr ⟨c,mem_pairs.mpr ⟨u,v⟩⟩⟩,rfl⟩

namespace Guess

def sampled (y : Guess α β γ) := y.batches.flatten

noncomputable def changes (y : Guess α β γ) : Matrix α β := fun i j => readValue y.data (i,j)

variable [DecidableEq γ]

def test (y : Guess α β γ) (g : γ) := decide (g ∈ y.chosen)
def columns (y : Guess α β γ) (J : List β) (f : β → γ) := J.filter (fun j => y.test (f j))

noncomputable def predict (y : Guess α β γ) (J : List β) (f : β → γ) (n : Rat)
    (a : Nat) (S : Matrix α β) : Matrix α β :=
  fun i j => decoded (a*n) y.batches (signal J S y.changes f y.test y.r i j)

end Guess

variable [DecidableEq γ]

def admissible (I : List α) (J : List β) (G : List γ) (f : β → γ) (a h M : Nat) :=
  (messages I J G a h M).filter (fun y => decide (250*(y.columns J f).length ≤ I.length))

theorem admissible_length (I : List α) (J : List β) (G : List γ) (f : β → γ) (a h M : Nat)
    (l : I.length = J.length) :
    (admissible I J G f a h M).length ≤ messageCount I.length G.length a h M :=
  (messages_length I J G a h M l) ▸ List.length_filter_le _ _

theorem admissible_budget (t : y ∈ admissible I J G f a h M) :
    y.sampled.length = h*a ∧ y.sampled ⊆ I ∧ 250*(y.columns J f).length ≤ I.length := by
  obtain ⟨s,v⟩ := List.mem_filter.mp t
  have p := batch_length (mem_messages.mp s).2.2.1
  exact ⟨p.1,p.2,of_decide_eq_true v⟩

omit [DecidableEq γ] in
theorem decoded_congr {D : List (List α)} {s t : α → Rat} {q : Rat}
    (h : ∀ i ∈ D.flatten, s i = t i) : decoded q D s = decoded q D t := by
  have step (x : Rat) : accepts q D (fun l => total l s) x ↔ accepts q D (fun l => total l t) x := by
    have e : scoreOf q D (fun l => total l s) x = scoreOf q D (fun l => total l t) x := by
      exact prod_congr fun l hl => congrArg (fun u => miss q u x)
        (total_congr fun i hi => h i (List.mem_flatten.mpr ⟨l,hl,hi⟩))
    rw [accepts,e]; exact Iff.rfl
  unfold decoded decode
  rw [show accepts q D (fun l => total l s) = accepts q D (fun l => total l t)
    from funext fun x => propext (step x)]

end FJ.MaxDet.Recovery
