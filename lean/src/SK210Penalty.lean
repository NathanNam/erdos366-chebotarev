import SK197End
import OAI.NumberTheory.Beal.WindowProtocol.Transmit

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

variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J D N)

/-- Start the actual live multiplexer with the power penalty installed.
The score of each signal and noise variable is untouched. -/
def sensorW210 (T b α ε : ℝ) : PowerPrice.Var (P.Assign b) P.Term → ℝ :=
  PowerPrice.extend (P.Assign b) (PowerPrice.wt (P.score 1 T 0 0) b)
    (PowerPrice.charges P.weight α b ε)

/-- Unit direction supported on the marker variables only. -/
def sensorF210 (b α : ℝ) : PowerPrice.Var (P.Assign b) P.Term → ℝ :=
  PowerPrice.extend (P.Assign b) 0 (PowerPrice.charges P.weight α b 1)

theorem uncharge210 (T b α ε : ℝ) :
    sensorW210 P T b α ε + (-ε) • sensorF210 P b α =
      PowerPrice.extend (P.Assign b) (PowerPrice.wt (P.score 1 T 0 0) b) 0 := by
  funext i
  rcases i with i | i <;>
    simp [sensorW210,sensorF210,PowerPrice.extend,PowerPrice.charges]

variable [NumberField K] [Finite X] [Nonempty X] [Fintype J] [Fintype D]
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S : Gauss.System e} (Z : Gauss.Zoom S)

attribute [local instance] Cone.costs

/-- Instantiate the penalty bound at the actual sensor data. The
strict floor-score inequalities hold simultaneously for all slots.
This is the payment step in WindowProtocol/Transmit. -/
theorem sensorPayable210 (v₀ : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T : ℝ in atTop, PowerPrice.Payable Z (fun n => P.rig e 1 T true n)
      (P.score 1 T 0 0) P.weight := by
  have := bose
  have := Degree.penaltyTheory
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v₀ hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => WindowPrice.Mux.height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (WindowPrice.Mux.height_pos one_pos hT).ne'

/-- Identify the signed movement of the cold trial at the two weights
with the drop paid by the installed sensor theory. -/
theorem sensorDrop210 (S : Gauss.System e) (T b α ε : ℝ) :
    let J₀ := (P.rig e 1 T true b).trial.price S.arena S.cold
    J₀ (sensorW210 P T b α ε + (-ε) • sensorF210 P b α) -
      J₀ (sensorW210 P T b α ε) =
    (P.rig e 1 T true b).drop S (PowerPrice.wt (P.score 1 T 0 0) b)
      (PowerPrice.charges P.weight α b ε) := by
  rw [uncharge210]
  rfl

/-- The actual second movement term in the two-state estimate, in
the ordered zoom limit. No constraint on the tags or on α is used. -/
theorem sensorPenalty210 (v₀ : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T : ℝ in atTop, ∀ α ε κ : ℝ, 0 < ε → 0 ≤ κ →
      Asymptotic.mk Z.U (fun j =>
        let b := (Z.b j : ℝ)
        let J₀ := (P.rig e 1 T true b).trial.price S.arena S.cold
        κ/ε * (J₀ (sensorW210 P T b α ε + (-ε) • sensorF210 P b α) -
          J₀ (sensorW210 P T b α ε))) ≤
      Asymptotic.const Z.U (κ * ∑ i, P.weight i * PowerPrice.lossRate α) := by
  filter_upwards [sensorPayable210 P Z v₀ hs] with T hp
  intro α ε κ hε hk
  dsimp only
  simp_rw [sensorDrop210]
  rw [Asymptotic.mk_const_mul]
  refine (smul_le_smul_of_nonneg_left (hp α ε hε) (div_nonneg hk hε.le)).trans_eq ?_
  rw [← Asymptotic.const_mul,← mul_assoc,div_mul_cancel₀ κ hε.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sensorW210
#print axioms Erdos366.Skeleton.Neutral.sensorF210
#print axioms Erdos366.Skeleton.Neutral.uncharge210
#print axioms Erdos366.Skeleton.Neutral.sensorPayable210
#print axioms Erdos366.Skeleton.Neutral.sensorDrop210
#print axioms Erdos366.Skeleton.Neutral.sensorPenalty210
