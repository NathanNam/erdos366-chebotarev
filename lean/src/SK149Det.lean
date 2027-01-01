import SK147End

/-! Exact correction from the rescaled active rows in a fixed stage.
The mean is over all embeddings. The coefficient is the unnormalized
mass of the row, including every occurrence at a positive layer. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField MeasureTheory Finset
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E]

theorem avgLogQuotient {I : Type} [Fintype I] {z : E} (hz : z ≠ 0)
    (a : I → E) (ha : ∀ i, a i ≠ 0) (m : I → ℕ) :
    RowSystem.avgLog (z / ∏ i, a i ^ m i) =
      RowSystem.avgLog z - ∑ i, (m i : ℝ) * RowSystem.avgLog (a i) := by
  have h (τ : E →ₐ[ℚ] ℂ) :
      Real.log ‖τ (z / ∏ i, a i ^ m i)‖ =
        Real.log ‖τ z‖ - ∑ i, (m i : ℝ) * Real.log ‖τ (a i)‖ := by
    have nz (i : I) (_ : i ∈ (univ : Finset I)) : ‖τ (a i ^ m i)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (pow_ne_zero _ (ha i)))
    rw [map_div₀,norm_div,map_prod,norm_prod,Real.log_div
      (norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hz))
      (prod_ne_zero_iff.mpr nz),Real.log_prod nz]
    simp only [map_pow,norm_pow,Real.log_pow]
  unfold RowSystem.avgLog
  simp_rw [h]
  rw [sum_sub_distrib,sub_div]
  congr 1
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,mul_div_assoc]

variable [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

theorem logBridge (hp : padded d b) :
    graphLog d b = d.rows.logdet -
      ∑ i : ↥d.positiveMass, R (counts d.marked i.val) * RowSystem.avgLog (b.a i) := by
  have point (g : Gal(E/ℚ)) (u : ℝ) :
      RowSystem.avgLog (transformedDet d b g u) / u^2 =
        d.rows.slotLog g u / u^2 - ∑ i : ↥d.positiveMass,
          (counts d.marked i.val g u : ℝ) / u^2 * RowSystem.avgLog (b.a i) := by
    rw [d.rows.slotLog_multDet,transformedDet,
      avgLogQuotient (d.rows.multDet_ne g u) b.a (fun i => (hp.1 i).1),sub_div,sum_div]
    simp only [div_mul_eq_mul_div]
  have int (g : Gal(E/ℚ)) (i : ↥d.positiveMass) (_ : i ∈ (univ : Finset ↥d.positiveMass)) :
      Integrable (fun u => (counts d.marked i.val g u : ℝ) / u^2 * RowSystem.avgLog (b.a i))
        (volume.restrict (Set.Ioi (0:ℝ))) :=
    (Mesh.integrable (d.step i.val) g (fun z => z) rfl 2).integrable.mul_const _
  have slot (g : Gal(E/ℚ)) :
      (∫ u in Set.Ioi (0:ℝ), RowSystem.avgLog (transformedDet d b g u) / u^2) =
        (∫ u in Set.Ioi (0:ℝ), d.rows.slotLog g u / u^2) -
        ∑ i : ↥d.positiveMass,
          (∫ u in Set.Ioi (0:ℝ), (counts d.marked i.val g u : ℝ) / u^2) *
            RowSystem.avgLog (b.a i) := by
    simp_rw [point]
    rw [integral_sub (d.logInt g).integrable (integrable_finsetSum _ (int g)),
      integral_finsetSum _ (int g)]
    simp_rw [integral_mul_const]
  unfold graphLog RowSystem.logdet
  simp_rw [slot]
  rw [sum_sub_distrib]
  congr 1
  rw [sum_comm]
  simp only [R,sum_mul]

end
end Erdos366.Skeleton.Neutral
