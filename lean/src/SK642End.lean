import SK641End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

variable {X C : Matrix ι ι ℂ} {r : ℝ} {z : ℂ}

def loss642 (r : ℝ) (k : ℕ) : ℝ := 8*r^(k+1)/(1-r)^2

theorem residualBound642 (xs : X.IsSymm) (hx : ‖X‖ < 1)
    (hc : ‖C‖ ≤ r) (hr : r < 1) (hz : ‖z‖ = 1)
    (W h : ι → ℂ) (k : ℕ) :
    ‖tail638 X C W h k z‖ ≤ loss642 r k * (Q X W + (increment C 0 0 h).re) := by
  let V := shift (z^2 • X) (z • W) h
  let B := block638 X C k
  let R := (denom (z^2 • X) C)⁻¹
  let S := Q X W + (increment C 0 0 h).re
  have hR : (1-r)*‖R‖ ≤ 1 := inverse641 hx hc hr hz
  have hB : ‖B‖ ≤ r^(k+1) := powers641 hx hc k
  have hV : (1-r)*(∑ i, ‖V i‖^2) ≤ 8*S := by
    have hh := shift637 hc hr (inside638 hx hz) (z • W) h
    rw [(rotation641 xs hx hz W).2,square637,hermitian_norm_sum] at hh
    exact hh
  have hd : 0 < 1-r := sub_pos.mpr hr
  have hp : 0 ≤ r := (norm_nonneg C).trans hc
  change ‖z^(2*k)*(V ⬝ᵥ (B*R) *ᵥ V)‖ ≤ loss642 r k * S
  rw [norm_mul,norm_pow,hz,one_pow,one_mul]
  refine (bilinear_estimate (B*R) V).trans ?_
  rw [loss642,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd)]
  calc
    _ ≤ (‖B‖ * ‖R‖) * (∑ i, ‖V i‖ ^ 2) * (1-r)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (by positivity)) (sq_nonneg _)
    _ = (‖B‖ * ((1-r)*‖R‖)) * ((1-r)*(∑ i, ‖V i‖^2)) := by ring
    _ ≤ (r^(k+1) * 1) * (8*S) := by
      refine mul_le_mul (mul_le_mul hB hR (by positivity) (by positivity)) hV
        (by positivity) (by positivity)
    _ = _ := by ring

theorem limit642 (hp : 0 ≤ r) (hr : r < 1) :
    Tendsto (loss642 r) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp hr
  unfold loss642
  simpa only [Function.comp_def,mul_zero,zero_div] using
    ((ht.comp (tendsto_add_atTop_nat 1)).const_mul (8:ℝ)).div_const ((1-r)^2)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss642
#print axioms Erdos366.Skeleton.Neutral.residualBound642
#print axioms Erdos366.Skeleton.Neutral.limit642
