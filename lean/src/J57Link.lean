import J57Base
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Edge Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

open scoped MatrixOrder ComplexOrder
variable [Fintype ι] (ρ : ι → ℝ) (T : Matrix n n ℂ)

/-- A node with its incoming positive edge. Two triangular restrictions
share one frequency order across the boundary between successive nodes. -/
structure Link (ι n : Type) [Fintype n] [DecidableEq n] where
  e : n → ι
  l : n → ℝ
  U : Matrix n n ℂ
  L : Matrix n n ℂ
  G : Matrix n n ℂ
  K : Matrix n n ℂ
  gp : G.PosDef
  ks : K.IsSymm
  pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef
  gu : G = Uᴴ⁻¹ * U⁻¹
  gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K
  hi : Function.Injective l
  hu : ∀ k r, U k r ≠ 0 → l k ≤ l r

def inlet : List (Link ι n) → Matrix n n ℂ
  | [] => T
  | b :: _ => b.L

def Aligned : List (Link ι n) → Prop
  | [] => IsUnit T.det
  | b :: bs =>
    (∀ t i, inlet T bs t i ≠ 0 → b.l i ≤ b.l t) ∧
    (∀ i, (Real.exp (ρ (b.e i)) : ℂ) = b.U i i * inlet T bs i i) ∧ Aligned bs

def circuit (a : ℕ → n → ℂ) : List (Link ι n) → List (Node (ι → ℂ) n)
  | [] => []
  | b :: bs =>
    from_factors (rotateRow ρ b.e) b.gp b.ks b.pd b.gu b.gl (a bs.length) :: circuit a bs

def central (b : Link ι n) := b.Uᵀ * b.K * b.U

def exactCoeff (b : Link ι n) (bs : List (Link ι n)) (z : ι → ℂ) : Triple n ℂ :=
  let C := central b
  let B := core ρ b.e (circuit ρ 0 bs) C z
  let Λ := rotateRow ρ b.e z
  ⟨transmission b.U (inlet T bs) C B Λ (diagonal (z ∘ b.e)),
    direct b.U C B Λ, conjugate b.U B Λ⟩

/-- Count from the tail. Entry zero of a is the last local input. -/
def ideal (z : ι → ℂ) (a : ℕ → n → ℂ) (u : n → ℂ) : List (Link ι n) → n → ℂ
  | [] => u
  | b :: bs => act (exactCoeff ρ T b bs z) (z ∘ b.e) 0
      (ideal z a u bs) (a bs.length) (star (a bs.length))

def used (bs : List (Link ι n)) : Set ι := {j | ∃ b ∈ bs, ∃ i, b.e i = j}

omit [Fintype ι] in
theorem inlet_unit {bs : List (Link ι n)} (ha : Aligned ρ T bs) :
    IsUnit (inlet T bs).det := by
  cases bs with
  | nil => exact ha
  | cons b bs =>
    obtain ⟨_,hc,ht⟩ := node_factors b.gp b.ks b.pd b.gu b.gl
    exact (isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_left (t_unit hc ht))

theorem circuit_rows (a : ℕ → n → ℂ) (bs : List (Link ι n)) :
    ∀ d ∈ circuit ρ a bs, ∃ j, d.rot = rotateRow ρ j := by
  induction bs with
  | nil => simp [circuit]
  | cons b bs ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact ⟨b.e,rfl⟩
    exact ih d h

theorem circuit_same (a : ℕ → n → ℂ) (bs : List (Link ι n)) :
    Same (circuit ρ a bs) (circuit ρ 0 bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .cons ⟨rfl,rfl,rfl⟩ ih
end
end Erdos366.Chain
