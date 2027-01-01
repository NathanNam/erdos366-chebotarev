import SK227End
import SK147Portal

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

omit [IsGalois ℚ E] in
/-- A fixed label permutes the embeddings. Change from ring maps to
the rational algebra maps used in the packet's square mean. -/
theorem twist244 (g : Gal(E/ℚ)) (z : E) :
    (𝔼 φ : E →+* ℂ, ‖φ (g z)‖^2) =
      (∑ σ : E →ₐ[ℚ] ℂ, ‖σ z‖^2) / (Module.finrank ℚ E : ℝ) := by
  have h : (𝔼 φ : E →+* ℂ, ‖φ (g z)‖^2) = (𝔼 φ : E →+* ℂ, ‖φ z‖^2) :=
    Emb.expect_comp g.toRingHom (fun φ : E →+* ℂ => ‖φ z‖^2)
  rw [h, expect_eq_sum_div_card, card_univ, Embeddings.card]
  exact congrArg (fun u : ℝ => u / (Module.finrank ℚ E : ℝ))
    (Equiv.sum_comp (RingHom.equivRatAlgHom E ℂ) (fun σ => ‖σ z‖^2))

variable (p : Plan d G) (a : Fin p.A) (i : ↥d.positiveMass) (l : L)

def sample244 (k : Fin (batch G)) (z : (p.pkt a (.inl (.inl i))).Ω) : E :=
  (p.pkt a (.inl (.inl i))).leaf l k z

omit [IsGalois ℚ E] in
theorem denominator244 :
    0 < (Fintype.card (p.pkt a (.inl (.inl i))).Ω : ℝ) * batch G *
      Module.finrank ℚ E :=
  mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (batch_pos G))
    (Nat.cast_pos.mpr Module.finrank_pos)

omit [IsGalois ℚ E] in
/-- Actual current leaves, averaged over the whole batch and the
whole assignment space, with no bound on any individual sample. -/
theorem pool244 (g : Gal(E/ℚ)) :
    (𝔼 φ : E →+* ℂ, 𝔼 k, 𝔼 z, ‖φ (g (sample244 d p a i l k z))‖^2) =
      squareMean d p a (.inl i) l := by
  have per (k : Fin (batch G)) :
      (𝔼 φ : E →+* ℂ, 𝔼 z, ‖φ (g (sample244 d p a i l k z))‖^2) =
      𝔼 z, (∑ σ : E →ₐ[ℚ] ℂ, ‖σ (sample244 d p a i l k z)‖^2) /
        (Module.finrank ℚ E : ℝ) := by
    rw [expect_comm]
    simp_rw [twist244]
  rw [expect_comm]
  simp_rw [per]
  rw [expect_comm]
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,sample244,
    squareMean,← Finset.sum_div,div_div,mul_comm,mul_assoc]

omit [IsGalois ℚ E] in
theorem rms244 (g : Gal(E/ℚ)) :
    (𝔼 φ : E →+* ℂ, 𝔼 k, 𝔼 z, ‖φ (g (sample244 d p a i l k z))‖^2) ≤
      rmsCap d p a i l ^ 2 := by
  rw [pool244]
  have h : Real.sqrt (squareMean d p a (.inl i) l) ≤ rmsCap d p a i l := le_max_right _ _
  exact (Real.sqrt_le_iff.mp h).2

omit [IsGalois ℚ E] in
theorem floor244 : 1 ≤ Real.sqrt (1 + rmsCap d p a i l ^ 2) := by
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The second label may vary with the embedding, as long as it is
the partner of the fixed first label at that embedding. -/
theorem partner244 (g : Gal(E/ℚ)) :
    (𝔼 φ : E →+* ℂ, 𝔼 k, 𝔼 z,
      (φ (g (sample244 d p a i l k z)) *
       φ (partner φ g (sample244 d p a i l k z))).re) =
      squareMean d p a (.inl i) l := by
  rw [← pool244 d p a i l g]
  refine expect_congr rfl fun φ _ => expect_congr rfl fun k _ => expect_congr rfl fun z _ => ?_
  rw [partner_spec, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twist244
#print axioms Erdos366.Skeleton.Neutral.sample244
#print axioms Erdos366.Skeleton.Neutral.denominator244
#print axioms Erdos366.Skeleton.Neutral.pool244
#print axioms Erdos366.Skeleton.Neutral.rms244
#print axioms Erdos366.Skeleton.Neutral.floor244
#print axioms Erdos366.Skeleton.Neutral.partner244
