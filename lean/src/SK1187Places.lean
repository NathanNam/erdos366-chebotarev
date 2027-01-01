import SK1186End
import SK1171End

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


open Finset
open scoped BigOperators
set_option maxHeartbeats 2200000
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

theorem embeddings1187 (f : InfinitePlace K → ℝ) :
    (𝔼 τ : K →+* ℂ, f (InfinitePlace.mk τ)) = ∑ v, (Place.inf v).weight * f v := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

theorem descend1187 (ι : K →+* F) (f : InfinitePlace K → ℝ) :
    (∑ w : InfinitePlace F, (Place.inf w).weight * f (InfinitePlace.mk (w.embedding.comp ι))) =
      ∑ v : InfinitePlace K, (Place.inf v).weight * f v := by
  rw [← embeddings1187,← embeddings1187,← Emb.expect_comp ι]
  refine expect_congr rfl fun τ _ => congrArg f ?_
  rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk τ)) with e | e
  · rw [e]
  exact InfinitePlace.mk_eq_iff.mpr (Or.inr (congrArg (fun t : F →+* ℂ => t.comp ι) e))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.embeddings1187
#print axioms Erdos366.Skeleton.Neutral.descend1187
