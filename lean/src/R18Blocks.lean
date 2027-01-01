import R18Real

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 OAI.NumberTheory.Beal.Jets NumberField Erdos366.Layer Erdos366.Flag

/-- One aligned list. Each occurrence retains its slot, order and field row.
The coordinate map stands for the inverse change of basis. -/
structure Block (p : Nat.Primes) (E : Type) [Field E] where
  I : Type
  fin : Fintype I
  m : ℕ
  τ : I → Layer.Slot p E
  q : I → ℕ
  F : Coordinates p E m
  rows : I → Fin m → E
  free : Independent τ rows

variable {p : Nat.Primes} {E : Type} [Field E]

def extend (A B : Block p E) (Z : B.I → Fin A.m → E) : Block p E :=
  letI := A.fin
  letI := B.fin
  ⟨A.I ⊕ B.I, inferInstance, A.m+B.m, Sum.elim A.τ B.τ, Sum.elim A.q B.q,
    diagonal A.F B.F, triangle A.rows Z B.rows, independent _ _ _ _ _ A.free B.free⟩

def weight (A : Block p E) : ℝ :=
  letI := A.fin
  orderSum A.q

variable [NumberField E] [IsGalois ℚ E]

def localValue (A : Block p E) (w : Fin A.m → ℝ) (u : ℝ) : ℝ :=
  letI := A.fin
  signedCost A.τ A.q A.F A.rows (fun j => u * w j)

theorem local_continuous (A : Block p E) (w : Fin A.m → ℝ) : Continuous (localValue A w) := by
  let := A.fin
  exact (signed_laws A.τ A.q A.F A.rows A.free).2.2.2.1.comp
    (continuous_pi fun j => continuous_id.mul continuous_const)

theorem translate (A : Block p E) (w : Fin A.m → ℝ) (u s : ℝ) :
    localValue A (fun i => s + w i) u = localValue A w u + u * s * weight A := by
  let := A.fin
  have ht := (signed_laws A.τ A.q A.F A.rows A.free).2.2.2.2 (fun i => u * w i) (u * s)
  unfold localValue weight
  simp only [mul_add, add_comm (u*s), mul_comm (u*s)]
  simpa only [mul_comm (u*s)] using ht

def depthCost (A B : Block p E) (Z : B.I → Fin A.m → E) : ℝ :=
  letI := B.fin
  threshold B.τ B.q B.F (standard p (triangle A.rows Z B.rows))

theorem split_at (A B : Block p E) (Z : B.I → Fin A.m → E)
    (w : Fin A.m → ℝ) (v : Fin B.m → ℝ) (u : ℝ)
    (hg : ∀ i j, depthCost A B Z + u * v j ≤ u * w i) :
    localValue (extend A B Z) (Fin.append w v) u = localValue A w u + localValue B v u := by
  let := A.fin
  let := B.fin
  have he : (fun i => u * Fin.append w v i) =
      Fin.append (fun i => u * w i) (fun j => u * v j) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  unfold localValue
  refine (congrArg (signedCost (Sum.elim A.τ B.τ) (Sum.elim A.q B.q) (diagonal A.F B.F) (triangle A.rows Z B.rows)) he).trans ?_
  exact add_signed A.τ B.τ A.q B.q A.F B.F (standard p (triangle A.rows Z B.rows))
    A.free B.free _ _ hg

end
end Erdos366.Split
