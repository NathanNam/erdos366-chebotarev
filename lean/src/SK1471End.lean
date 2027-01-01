import SK1470End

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


open scoped BigOperators
open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

open Erdos366.Noise
variable {K X D : Type} [Field K] [NumberField K] [Fintype X] [Fintype D]

variable [IsGalois ℚ K]

omit [IsGalois ℚ K] in
theorem places1471 (F : InfinitePlace K → ℝ) :
    (𝔼 φ, F (InfinitePlace.mk φ)) =
      ∑ v, (Place.inf v).weight * F v := by
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const,InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

theorem partners1471 (φ ψ : K →+* ℂ) (he : InfinitePlace.mk φ = InfinitePlace.mk ψ) :
    partner φ = partner ψ := by
  rcases InfinitePlace.mk_eq_iff.mp he with h|h
  · rw [h]
  subst ψ
  funext g
  ext x
  apply (ComplexEmbedding.conjugate φ).injective
  rw [partner_spec (ComplexEmbedding.conjugate φ),ComplexEmbedding.conjugate_coe_eq,
    partner_spec,ComplexEmbedding.conjugate_coe_eq,ComplexEmbedding.conjugate_coe_eq,
    ComplexEmbedding.conjugate_coe_eq]

theorem fee1471 (g : D → Gal(K/ℚ)) (B : D → Band) (κ : ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight * raw874 g v.embedding B κ) =
      𝔼 φ, raw874 g φ B κ := by
  rw [← places1471 (fun v => raw874 g v.embedding B κ)]
  refine expect_congr rfl fun φ _ => ?_
  have he := partners1471 (InfinitePlace.mk φ).embedding φ (InfinitePlace.mk_embedding _)
  simp only [raw874,cross873,he]

omit [IsGalois ℚ K] in
theorem variance1471 (f : X → K) (g : D → Gal(K/ℚ)) (B : D → Band) (κ : ℝ) :
    (∑ v : InfinitePlace K, (Place.inf v).weight * moment859 B κ
      (fun a i => v.embedding (g i (centered1470 f a)))) =
        mass843 B κ * variance1470 f := by
  rw [← places1471 (fun v => moment859 B κ (fun a i => v.embedding (g i (centered1470 f a))))]
  exact moment1470 f g B κ


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.places1471
#print axioms Erdos366.Skeleton.Neutral.partners1471
#print axioms Erdos366.Skeleton.Neutral.fee1471
#print axioms Erdos366.Skeleton.Neutral.variance1471
