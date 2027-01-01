import SK406Rate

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

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem finite406 {L : Type} [Finite L] (x : L → F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, ∀ i : L, ∀ z : F, IsIntegral ℤ z →
      (S.lab (Z.cold v j)).av (S.arena.emb (x i * z)) < Real.exp (δ / (Z.b j : ℝ)) := by
  filter_upwards [eventually_all.mpr (fun i => scalar406 Z v (x i) hδ)] with j hj
  intro i z hz
  have hi := abv_le_one_of_isIntegral (S.lab (Z.cold v j)).ultra
    (map_isIntegral_int S.arena.emb hz)
  rw [map_mul,map_mul]
  exact (mul_le_of_le_one_right ((S.lab (Z.cold v j)).av.nonneg _) hi).trans_lt (hj i)

theorem units406 {L : Type} [Finite L] (x : L → Fˣ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, ∀ i : L,
      (S.lab (Z.cold v j)).av (S.arena.emb (x i)) < Real.exp (δ / (Z.b j : ℝ)) ∧
      (S.lab (Z.cold v j)).av (S.arena.emb (↑((x i)⁻¹):F)) < Real.exp (δ / (Z.b j : ℝ)) := by
  exact eventually_all.mpr (fun i =>
    (scalar406 Z v (x i) hδ).and (scalar406 Z v (↑((x i)⁻¹):F) hδ))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.finite406
#print axioms Erdos366.Skeleton.Neutral.units406
