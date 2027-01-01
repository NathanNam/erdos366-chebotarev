import SK1038End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 74000

theorem radii1039 (I : Sector) (l ρ : Fin (N+1) → D → ℝ) (s : ℝ) :
    I.mass * (∑ k, ∑ i, (s * ρ k i)/l k i) =
      s * (∑ k, ∑ i, (I.mass/l k i) * ρ k i) := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem uniform1039 (l : Fin (N+1) → D → ℝ) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (I : Sector) (s : ℝ) (ρ : Fin (N+1) → D → ℝ),
      I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, (s * ρ k i)/l k i) + ε/2 ≤
      ε - s * (∑ k, ∑ i, (I.mass/l k i)*ρ k i) := by
  let d₀ := (Fintype.card D:ℝ) * (2 * ((N+1:ℕ):ℝ) * (4*(4*B)^2))
  have hd : 0 ≤ d₀ := by unfold d₀; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (d₀/(ε/2))] with S hs hu I s ρ
  have ht : d₀/S ≤ ε/2 := by
    rw [div_le_iff₀ hs,mul_comm]
    exact (div_le_iff₀ (half_pos he)).mp hu
  have h := (mul_le_of_le_one_left (div_nonneg hd hs.le) I.mass_le_one).trans ht
  rw [mul_sub,radii1039]
  dsimp only [d₀] at h
  simp only [← mul_div_assoc] at h ⊢
  linarith only [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radii1039
#print axioms Erdos366.Skeleton.Neutral.uniform1039
