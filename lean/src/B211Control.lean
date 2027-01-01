import B211Arch
import B211Den
import B211Sem
import B211Places

namespace Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}

variable [Fintype X]

/-- The two data shared by the whole family, fixed before the power
or the removed exponent set. The norm is Frobenius at infinity and
the maximum of the coordinates at finite places. -/
def Control (S : I → X → MvPolynomial (Option ν) K) (D a : ℕ) (F : ℝ) : Prop :=
  0 < a ∧ 0 ≤ F ∧
    ∀ j n (d : ν →₀ ℕ) (B : Finset ℕ), B ⊆ Finset.range (n * D + 1) →
      let Z := correction (S j) n d B
      (∀ x, IsIntegral ℤ ((a : K)^n * Z x)) ∧
      (∀ w : Place K, placeNorm w Z ≤ Real.exp (n*F)) ∧
      (∀ w : FinPlace K, ¬ w.resPrime.val ∣ a → placeNorm (.fin w) Z ≤ 1)

theorem control [Finite I] (S : I → X → MvPolynomial (Option ν) K) (D : ℕ) :
    ∃ a F, Control S D a F := by
  obtain ⟨a,ha,hi⟩ := common_den S
  obtain ⟨A,hA,harch⟩ := common_arch S D
  obtain ⟨P,_,hp⟩ := finite_rate K ha
  refine ⟨a,max A P,ha,hA.trans (le_max_left _ _),fun j n d B hB =>
    ⟨hi j n d B,?_,fun w hw => ?_⟩⟩
  · rintro (v | w)
    · rw [norm_inf]
      exact (harch j v.embedding n d B hB).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg n)))
    · refine norm_fin_le w _ (Real.exp_pos _).le fun x => ?_
      exact ((Other.finite_bound w ha (hi j n d B x)).trans (hp w n)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)))
  exact norm_fin_le w _ zero_le_one fun x => outside_bound w ha (hi j n d B x) hw

/-- Package exactly the estimates needed for simultaneous approximation. -/
def Allowed [Fintype Y] (a n : ℕ) (F : ℝ) (Z : Place K → Y → K) : Prop :=
  ∀ v ∈ infinity K,
    (∀ y, IsIntegral ℤ ((a : K)^n * Z v y)) ∧
    (∀ w : Place K, placeNorm w (Z v) ≤ Real.exp (n*F)) ∧
    (∀ w : FinPlace K, ¬ w.resPrime.val ∣ a → placeNorm (.fin w) (Z v) ≤ 1)

def atInf (Z : InfinitePlace K → Y → K) : Place K → Y → K
  | .inf v => Z v
  | .fin _ => 0

theorem allowed {S : InfinitePlace K → X → MvPolynomial (Option ν) K}
    (hc : Control S D a F) (n : ℕ) (d : ν →₀ ℕ)
    (B : InfinitePlace K → Finset ℕ) (hb : ∀ v, B v ⊆ Finset.range (n * D + 1)) :
    Allowed a n F (atInf fun v => correction (S v) n d (B v)) := by
  intro w hw
  obtain ⟨v,rfl⟩ := split_inf hw
  exact hc.2.2 v n d _ (hb v)


end
end Erdos366.Prices.Other
