import G59Apply

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I K X : Type} [Field K] {v : AbsoluteValue K ℝ} {Z : I → Type} {F : I → Finset Plane}

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Torus Erdos366.Prices.Other Erdos366.Prices.Laws
open Erdos366.Prices.LocalCost Erdos366.Prices.Cut NumberField
local notation "Qbar" => AlgebraicClosure ℚ
variable {ν : Type} {t : ℝ} [Fintype I] [Fintype X] [∀ i, Fintype (Z i)]
variable {S : (∀ i, Z i) → X → MvPolynomial ν K}
variable {a : ℕ → Plane}

open MeasureTheory
open scoped RealInnerProductSpace
variable {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {ρ : PairLaws Qbar} {ht : 0 < t}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}


/-- Two states in the application after fixing b. The penalty profile f
is zero on sensor variables and the sensor shift s is zero on penalties
in that application. The identities also allow overlap. -/
def pair (S : ((∀ i, Z i) × X) → MvPolynomial (Option ν) K)
    (κ b ε M B : ℝ) (hk : 0 < κ) (hε : 0 < ε) (s f : ν → ℝ) :
    Presentation K Z X ν where
  S := S
  idx := Bool
  formal := id
  u j := if j then fun o => (κ/b) * o.elim (-M) s else (-ε) • pad f
  mass j := if j then 1 else κ/ε
  M := B
  shift_zero j h := by cases j <;> simp_all [pad]
  nonneg j := by cases j <;> simp [div_nonneg hk.le hε.le]

variable {κ b ε M B : ℝ}

omit [Fintype I] [Fintype X] [∀ i, Fintype (Z i)] in
/-- The resulting log radii are −M, the sensor log radii, and −b f. -/
theorem pair_radii (S : ((∀ i, Z i) × X) → MvPolynomial (Option ν) K)
    (hk : 0 < κ) (hb : 0 < b) (hε : 0 < ε) (s f : ν → ℝ) :
    let p := pair S κ b ε M B hk hε s f
    (κ/b)⁻¹ • ∑ j, p.mass j • p.u j =
      fun o : Option ν => o.elim (-M) (fun j => s j - b * f j) := by
  dsimp only [pair]
  rw [Fintype.sum_bool]
  funext x
  cases x <;> simp [pad] <;> field_simp
  ring

theorem pair_amount (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (S : (∀ i, Z i) → X → MvPolynomial ν K)
    (T : ((∀ i, Z i) × X) → MvPolynomial (Option ν) K)
    (w : ν → ℝ) (F : I → Finset Plane) (hk : 0 < κ) (hε : 0 < ε) (s f : ν → ℝ) :
    let p := pair T κ b ε M B hk hε s f
    let c := conePrice i H L S w F
    stateCost i H J L S w F (κ/b) p =
      (κ/b) * B +
        (conePrice i J L (Function.curry T)
          (pad w + fun o => (κ/b) * o.elim (-M) s) F - c) +
        (κ/ε) * (conePrice i H L S (w + (-ε) • f) F - c) := by
  dsimp only [pair,stateCost]
  rw [Fintype.sum_bool]
  simp only [statePrice,id_eq,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [← add_assoc]
  rfl

end
end Erdos366.ConeBridge
