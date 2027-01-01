import SK401Clear
import SK289Quote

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


open Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
set_option maxHeartbeats 5200000

theorem rate406 (a : ℝ) (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, 1 < a ^ Z.t j * Real.exp (δ / (Z.b j : ℝ)) := by
  have h := (Z.tendsto_t.mul_const (-Real.log a))
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with j hj
  rw [Real.rpow_def_of_pos ha, ← Real.exp_add,Real.one_lt_exp_iff]
  have hi : -(Real.log a * Z.t j) < δ / (Z.b j : ℝ) := by
    apply (lt_div_iff₀ (Z.b_pos_real j)).mpr
    convert hj using 1
    ring
  linarith only [hi]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem scalar406 (x : F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, (S.lab (Z.cold v j)).av (S.arena.emb x) < Real.exp (δ / (Z.b j : ℝ)) := by
  obtain ⟨d,hd,hx⟩ := Gauss.denominator x
  have hp := v.abv.pos (show (d:K) ≠ 0 by exact_mod_cast hd)
  filter_upwards [rate406 Z _ hp hδ] with j hj
  have he : (S.lab (Z.cold v j)).av (d:S.B) = v.abv (d:K) ^ Z.t j := by
    simpa only [map_intCast] using S.av_base (Z.t_pos j) (Z.cold v j) (d:K)
  have hi := abv_le_one_of_isIntegral (S.lab (Z.cold v j)).ultra
    (map_isIntegral_int S.arena.emb hx)
  rw [map_mul,map_intCast,map_mul,he] at hi
  exact (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hp _)).mp (hi.trans_lt hj)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rate406
#print axioms Erdos366.Skeleton.Neutral.scalar406
