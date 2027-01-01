import ExteriorCombined
import ExteriorPopulation
import SupplyInputs

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

open Reflection
variable [IsGalois ℚ K] {T : Slots K M} {I J : Type} {Z n z : ℕ}

def line (W : Batch T I J Z) (D : Mesh) (k : ℕ) (X : ℝ) : I ⊕ J → ℝ
  | .inl i => sourceLoss (W.source i) (W.ask i) D k X
  | .inr j => sinkLoss (W.sink j) D k X (W.take j)

structure Legal (W : Batch T I J Z) : Prop where
  source : ∀ i, Matched (W.source i) (W.ask i)
  sink : ∀ j, compatible (W.sink j) (W.take j)

theorem line_cost (W : Batch T I J Z) (h : Legal W) (hk : 0 < k)
    (hX : 192 ≤ X) (hM : 385 ≤ (M:ℝ))
    (hD : ∀ A : Station K M, A.T = T → A.Supports D X) (i : I ⊕ J) :
    line W D k X i ≤
    9 * (2 * ((fixes T).card:ℝ) * (768 * bound Z / ((M:ℝ)-1))) := by
  cases i with
  | inl i =>
    have e := combined (W.source i) (W.ask i) hk hX (hD _ (W.sourceT i)) hM (h.source i)
    simpa only [line,rate,population_eq,W.sourceT,Nat.cast_mul,Nat.cast_ofNat] using e
  | inr j =>
    refine (sink_bound (W.sink j) (W.take j) hk hX (hD _ (W.sinkT j)) hM (h.sink j)).trans ?_
    rw [rate,population_eq,W.sinkT,Nat.cast_mul,Nat.cast_ofNat,
        show bound (2*Z) = 4 * bound Z by simp [bound];ring]
    have hn : (0:ℝ) ≤ M-1 := by linarith
    have hnn : 0 ≤ bound Z := by unfold bound; positivity
    have hc : 0 ≤ 2 * ((fixes T).card:ℝ) * (768 * bound Z / ((M:ℝ)-1)) := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ 9 by norm_num) hc)
    ring

def charge (b z : ℕ) : ℝ := 9 * (2 * (b:ℝ)) * 768 * 1528 * z^2 * 2

theorem line_scale (W : Batch T I J Z) (h : Legal W) (hk : 0 < k)
    (hX : 192 ≤ X) (hM : 385 ≤ (M:ℝ))
    (hD : ∀ A : Station K M, A.T = T → A.Supports D X)
    {b : ℕ} (hf : (fixes T).card ≤ b) (hz : Z ≤ z*n) (i : I ⊕ J) :
    line W D k X i ≤ charge b z * n^2 / M := by
  have h1 : 0 < (M:ℝ)-1 := by linarith
  have h2 : 0 < (M:ℝ) := by linarith
  have h3 : 1 / ((M:ℝ)-1) ≤ 2 / (M:ℝ) := by
    rw [div_le_div_iff₀ h1 h2]; linarith
  have h4 : ((fixes T).card:ℝ) ≤ b := by exact_mod_cast hf
  have h5 : (Z:ℝ) ≤ z*(n:ℝ) := by exact_mod_cast hz
  refine (line_cost W h hk hX hM hD i).trans ?_
  calc
    _ = 9 * (2 * ((fixes T).card:ℝ) * (768 * ((Z:ℝ) * (1528*Z)) * (1/((M:ℝ)-1)))) := by
      unfold bound; ring
    _ ≤ 9 * (2 * (b:ℝ) * (768 * ((z*(n:ℝ)) * (1528*(z*(n:ℝ)))) * (2/(M:ℝ)))) := by gcongr
    _ = _ := by unfold charge; ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms line_cost
#print axioms line_scale
