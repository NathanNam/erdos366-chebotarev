import SK212Gamma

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


omit [IsGalois ℚ E] in
/-- The reserve is a full copy of the first two alphabets. Each of
its columns deducts D₀ once at each embedding. -/
theorem gammaFactors212 {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix (Fin (Fintype.card (Letters X Y))) (Letters X Y) (𝓞 E))
    (hm : Function.Bijective M.mulVec) (b : X → ℝ) (D₀ : ℝ) :
    (∑ j, gamma M (factors b D₀) (· < ·) j) =
      (Module.finrank ℚ E:ℝ) * ((∑ i, b i) + (Fintype.card (X ⊕ Y):ℝ) * (-D₀)) := by
  have hs : ∀ c : Letters X Y, 0 < factors b D₀ c := by
    rintro (i | i | i)
    · exact Real.exp_pos _
    · exact zero_lt_one
    · exact Real.exp_pos _
  rw [gamma212 M hm _ hs, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [factors,Sum.elim_inl,Sum.elim_inr,Real.log_exp,Real.log_one,
    Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gammaFactors212
