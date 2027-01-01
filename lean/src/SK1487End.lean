import SK1486End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {N M : ℕ} {Y Z : ℝ}

theorem coefficient1487 : 0 < jointConstant := by
  unfold jointConstant
  positivity

def residual1487 (N : ℕ) (Y : ℝ) := explicit1486 N Y / 2 - log Y

theorem bound1487 (hn : N ≤ M) (hy : 1 ≤ Y) :
    0 ≤ residual1487 N Y ∧ residual1487 N Y ≤ (1 + 2*jointConstant*M)/Y := by
  have hp : 0 < Y := zero_lt_one.trans_le hy
  have hc := coefficient1487
  have hu : sqrt (1+Y^2) ≤ 2*Y := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  let w := 1+Y^2+jointConstant*((N-1:ℕ):ℝ)*sqrt (1+Y^2)
  have hw : Y^2 ≤ w := by unfold w; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hw' := (pow_pos hp 2).trans_le hw
  have he : residual1487 N Y = (log w - log (Y^2))/2 := by
    unfold residual1487 explicit1486 w
    rw [log_pow]
    push_cast
    ring
  rw [he]
  refine ⟨div_nonneg (sub_nonneg.mpr (log_le_log (pow_pos hp 2) hw)) (by norm_num),?_⟩
  have hl := log_le_sub_one_of_pos (div_pos hw' (pow_pos hp 2))
  rw [log_div hw'.ne' (pow_pos hp 2).ne'] at hl
  have ht : jointConstant*((N-1:ℕ):ℝ)*sqrt (1+Y^2) ≤ jointConstant*M*(2*Y) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (show N-1 ≤ M by omega)) hc.le)
      hu (sqrt_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold w
  field_simp
  nlinarith only [ht,hy,show 0 ≤ jointConstant*(M:ℝ)*Y by positivity]

theorem limit1487 {R : Type} {l : Filter R} {y : R → ℝ} (hy : Tendsto y l atTop)
    (n : R → ℕ) (hn : ∀ i, n i ≤ M) :
    Tendsto (fun i => residual1487 (n i) (y i)) l (𝓝 0) := by
  have h := (hy.eventually (eventually_ge_atTop 1)).mono fun i hi => bound1487 (hn i) hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hy) (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coefficient1487
#print axioms Erdos366.Skeleton.Neutral.residual1487
#print axioms Erdos366.Skeleton.Neutral.bound1487
#print axioms Erdos366.Skeleton.Neutral.limit1487
