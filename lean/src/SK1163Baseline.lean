import SK1163Apply
import OAI.NumberTheory.Beal.Sensor.Toll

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


open Finset Real LocalModel LocalModel.BoseImpl Seed ProbeCalculus Profile
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 9000000
set_option maxRecDepth 60000
variable {B A : Type} [Field B] [CharZero B] [Field A] [CharZero A] [IsAlgClosed A]
    {p : Nat.Primes} (L : LocalModel B p) (I : Sector) (σ : A →+* B)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
variable {N : ℕ} (c : Sensor.Curve N)

/-- Shift back from the auxiliary floor and identify the integrand
of the actual baseline952. -/
theorem residual1163 (hc : c.Valid) (H a : ℝ) (h d : Fin (N+1) → ℝ)
    (hH : c.H = H-a) (hl : ∀ j, c.level j = h j-a)
    (hd : ∀ j, c.Q + c.slope j = ∑ k ∈ Iic j, d k)
    {r : ℝ} (hr : 0 < r) :
    c.resid r = baseline952 H h d r := by
  have hm (j : Fin (N+1)) : max 0 (c.full r - c.line j r) =
      max 0 (H - h j - ∑ k ∈ Iic j, d k/r) := by
    change listen (c.level j) (c.slope j) c.full r = _
    rw [hc.listen_full hr, hH, hl, hd, Finset.sum_div,show H-a-(h j-a) = H-h j by ring]
  unfold baseline952
  rw [c.resid_eq]
  refine le_antisymm ?_ (max_le (le_max_left ..) (sup'_le _ _ (fun j _ => ?_)))
  · rw [c.lid_eq, hm]
    exact max_le_max_left _ (le_sup' (fun j => H - h j - ∑ k ∈ Iic j, d k/r)
      (mem_univ (c.pivot r)))
  · refine le_trans (le_max_right 0 (H - h j - ∑ k ∈ Iic j, d k/r)) ?_
    rw [← hm j]
    exact max_le_max_left _ (sub_le_sub_left (c.lid_le_line r j) _)

theorem priceResidual1163 (hc : c.Valid) (H a : ℝ) (h d : Fin (N+1) → ℝ)
    (hH : c.H = H-a) (hl : ∀ j, c.level j = h j-a)
    (hd : ∀ j, c.Q + c.slope j = ∑ k ∈ Iic j, d k) :
    toll M I c.resid = toll M I (baseline952 H h d) := by
  unfold toll
  refine congrArg _ (funext fun k => ?_)
  exact MeasureTheory.integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr =>
    residual1163 c hc H a h d hH hl hd hr)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residual1163
#print axioms Erdos366.Skeleton.Neutral.priceResidual1163
