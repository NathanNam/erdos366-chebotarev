import R18Blocks

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 OAI.NumberTheory.Beal.Jets NumberField

structure Part (p : Nat.Primes) (E : Type) [Field E] where
  block : Block p E
  w : Fin block.m → ℝ

structure Stack (p : Nat.Primes) (E : Type) [Field E] (k : ℕ) where
  full : Block p E
  shifts : (ℕ → ℝ) → Fin full.m → ℝ
  part : ℕ → Part p E

variable {p : Nat.Primes} {E : Type} [Field E] {k : ℕ}

def start (D : Part p E) : Stack p E 1 :=
  ⟨D.block,fun t i => t 0 + D.w i,fun _ => D⟩

def insertBlock (A : Stack p E k) (D : Part p E) (Z : D.block.I → Fin A.full.m → E) :
    Stack p E (k+1) :=
  ⟨extend A.full D.block Z,fun t => Fin.append (A.shifts t) (fun i => t k + D.w i),
    fun j => if j = k then D else A.part j⟩

/-- The constructors enforce the triangular shape and the leading
independence. They put no constraint on the coefficients in earlier blocks. -/
inductive Built : {k : ℕ} → Stack p E k → Prop
  | first (D : Part p E) : Built (start D)
  | step {k : ℕ} (A : Stack p E k) (D : Part p E) (Z : D.block.I → Fin A.full.m → E)
      (h : Built A) : Built (insertBlock A D Z)

variable [NumberField E] [IsGalois ℚ E]

def diagonalTerm (D : Part p E) (u s : ℝ) :=
  localValue D.block D.w u + u * s * weight D.block

def diagonalSum (A : Stack p E k) (t : ℕ → ℝ) (u : ℝ) :=
  ∑ i ∈ Finset.range k, diagonalTerm (A.part i) u (t i)

theorem snoc_sum (A : Stack p E k) (D : Part p E) (Z : D.block.I → Fin A.full.m → E)
    (t : ℕ → ℝ) (u : ℝ) :
    diagonalSum (insertBlock A D Z) t u = diagonalSum A t u + diagonalTerm D u (t k) := by
  unfold diagonalSum
  rw [Finset.sum_range_succ]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
  · intro j hj
    simp only [insertBlock, ite_eq_right (Finset.mem_range.mp hj).ne]
  · simp only [insertBlock, ite_true]

def Gaps (k : ℕ) (M : ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ i, i+1 < k → M ≤ t i - t (i+1)

/-- The auxiliary weight bound keeps track of all earlier coordinates,
even when one of the blocks has no columns. -/
def Uniform (A : Stack p E k) (l M : ℝ) : Prop :=
  0 < k ∧ 0 ≤ M ∧ ∀ t, Gaps k M t →
    (∀ i, t (k-1) - M ≤ A.shifts t i) ∧
    (∀ u, l ≤ u → localValue A.full (A.shifts t) u = diagonalSum A t u)

theorem start_uniform (l : ℝ) (D : Part p E) : Uniform (start D) l ‖D.w‖ := by
  refine ⟨by decide, norm_nonneg _, fun t _ => ⟨?_,?_⟩⟩
  · intro i
    change t 0 - ‖D.w‖ ≤ t 0 + D.w i
    have h := norm_le_pi_norm D.w i
    rw [Real.norm_eq_abs] at h
    linarith only [h,neg_le_abs (D.w i)]
  · intro u _
    unfold diagonalSum
    rw [Finset.sum_range_one]
    exact translate D.block D.w u (t 0)

end
end Erdos366.Split
