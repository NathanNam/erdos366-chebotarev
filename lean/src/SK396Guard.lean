import SK393End
import SK384Edge

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss PowerPrice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X J I F B : Type} [Field K] [Field B] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5500000

theorem guard396 (v : AbsoluteValue B ℝ) (D p q : B)
    (κ M b a c : ℝ) (hb : 0 < b)
    (ha : max 0 (κ*M) / b < a) (hc : max 0 (κ*M) / b < c)
    (hD : v D = Real.exp (-((κ/b)*(-M))))
    (hp : v p = Real.exp (-a)) (hq : v q = Real.exp (-c)) :
    guard393 v D p q := by
  have h₀ : 0 ≤ max 0 (κ*M) / b := div_nonneg (le_max_left ..) hb.le
  have h₁ : (κ/b)*M ≤ max 0 (κ*M) / b := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_right ..) hb.le
  rw [guard393,hD,hp,hq,← Real.exp_add,← Real.exp_add]
  simp only [Real.exp_le_one_iff,mul_neg]
  exact ⟨by linarith,by linarith,by linarith⟩

variable [Fintype I]

theorem pulseEval396 (b : ℝ) (σ : F →+* B) (z : Option ν[b] → B) (i : I)
    (j : Fin (N+1)) :
    ev331 (noise298 P b) σ z (edge333 P b (ins331 (noise298 P b)) i j) =
      z (some (pulse290 P b i j)) := by
  rw [edge333,insert331,MvPolynomial.eval₂Hom_X']
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.guard396
#print axioms Erdos366.Skeleton.Neutral.pulseEval396
