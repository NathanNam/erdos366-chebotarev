import SK197Raw
import OAI.NumberTheory.Beal.Gauss.Sign

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators


/-- Multiply each variable by its assigned phase, leaving constants unchanged. -/
def spin209 {ν F : Type} [Field F] (χ : ν → F) (P : MvPolynomial ν F) :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (χ j) * MvPolynomial.X j) P

def phases209 {ν F : Type} [Field F] (χ : ν → F) : Prop :=
  ∀ j, ∃ n : ℕ, 0 < n ∧ χ j ^ n = 1

def lift209 {ν F : Type} [Field F] (χ : ν → F) : Option ν → F :=
  fun o => o.elim 1 χ

variable {ν F B X : Type} [Field F] [Field B]

theorem phasesLift209 {χ : ν → F} (h : phases209 χ) : phases209 (lift209 χ) := by
  rintro (_|j)
  · exact ⟨1, Nat.zero_lt_one, one_pow _⟩
  · exact h j

theorem phasesInv209 {χ : ν → F} (h : phases209 χ) :
    phases209 (fun j => (χ j)⁻¹) := by
  intro j
  obtain ⟨n,hn,hj⟩ := h j
  exact ⟨n,hn,by rw [inv_pow,hj,inv_one]⟩

theorem phaseNe209 {χ : ν → F} (h : phases209 χ) (j : ν) : χ j ≠ 0 := by
  obtain ⟨n,hn,hj⟩ := h j
  intro hz
  rw [hz,zero_pow hn.ne'] at hj
  exact zero_ne_one hj

/-- Generalizing the evaluation argument of Gauss/Sign.lean from signs
to coordinate scaling. Evaluation itself does not require torsion. -/
theorem evSpin209 (χ : ν → F) (e : F →+* B) (z : ν → B) (P : MvPolynomial ν F) :
    MvPolynomial.eval₂ e z (spin209 χ P) =
      MvPolynomial.eval₂ e (fun j => e (χ j) * z j) P := by
  let R := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (χ j) * MvPolynomial.X j)
  have he : (MvPolynomial.eval₂Hom e z).comp R =
      MvPolynomial.eval₂Hom e (fun j => e (χ j) * z j) := by
    apply MvPolynomial.ringHom_ext
    · simp [R]
    · intro j
      simp [R]
  exact DFunLike.congr_fun he P

theorem spinZero209 (χ : ν → F) : spin209 χ 0 = 0 := by
  unfold spin209
  exact map_zero _

theorem spinBack209 {χ : ν → F} (h : phases209 χ) (P : X → MvPolynomial ν F) :
    spin209 (fun j => (χ j)⁻¹) ∘ spin209 χ ∘ P = P := by
  let R (c : ν → F) := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => MvPolynomial.C (c j) * MvPolynomial.X j)
  have he : (R (fun j => (χ j)⁻¹)).comp (R χ) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · simp [R]
    · intro j
      simp only [R,RingHom.comp_apply,MvPolynomial.eval₂Hom_X',map_mul,
        MvPolynomial.eval₂Hom_C,RingHom.id_apply]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (phaseNe209 h j), map_one, one_mul]
  funext x
  exact DFunLike.congr_fun he (P x)

theorem spinNe209 {χ : ν → F} (h : phases209 χ) (P : X → MvPolynomial ν F) :
    spin209 χ ∘ P ≠ 0 ↔ P ≠ 0 := by
  constructor
  · intro hn hz
    apply hn
    rw [hz]
    funext x
    exact spinZero209 χ
  · intro hn hz
    apply hn
    rw [← spinBack209 h P, hz]
    funext x
    exact spinZero209 _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spin209
#print axioms Erdos366.Skeleton.Neutral.phases209
#print axioms Erdos366.Skeleton.Neutral.lift209
#print axioms Erdos366.Skeleton.Neutral.phasesLift209
#print axioms Erdos366.Skeleton.Neutral.phasesInv209
#print axioms Erdos366.Skeleton.Neutral.phaseNe209
#print axioms Erdos366.Skeleton.Neutral.evSpin209
#print axioms Erdos366.Skeleton.Neutral.spinZero209
#print axioms Erdos366.Skeleton.Neutral.spinBack209
#print axioms Erdos366.Skeleton.Neutral.spinNe209
