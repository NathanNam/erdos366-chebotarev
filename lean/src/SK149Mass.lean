import SK143Terms
import GainLevels

/-! The block densities have the same total first moment as the active rows.
The first-moment argument follows FitMass, keeping the symmetric block unevaluated. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField MeasureTheory Finset
open Global366 Global366.SlotEnergy Global366.GainLink Global366.GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8100

theorem integratedOrderSum {G I : Type} [Fintype G] [Fintype I] {D : Mesh}
    {q : I → Profile G} (hq : ∀ i, D.Step (q i)) :
    ∑ i, R (q i) = ∑ g, ∫ u in Set.Ioi (0:ℝ), (∑ i, (q i g u:ℝ)) / u^2 := by
  simp only [R, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [integral_finsetSum _ (fun i _ => Mesh.integrable (hq i) g (fun t => t) rfl 2)]

theorem integrableOrderSum {G I : Type} [Fintype I] {D : Mesh}
    {q : I → Profile G} (hq : ∀ i, D.Step (q i)) (g : G) :
    IntegrableOn (fun u => (∑ i, (q i g u:ℝ)) / u^2) (Set.Ioi (0:ℝ)) := by
  simp only [sum_div]
  exact integrable_finsetSum _ (fun i _ => Mesh.integrable (hq i) g (fun t => t) rfl 2)

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

theorem activeOrderSum : rTotal d = ∑ i, R (counts d.marked i) := by
  unfold rTotal
  rw [← Finset.sum_subtype d.positiveMass (by simp) (fun i => R (counts d.marked i))]
  refine sum_subset (subset_univ _) ?_
  intro i hi ho
  have hz := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
  exact le_antisymm hz (Component.Splice.Cross.nonneg_R _)

theorem massBalance :
    (∑ h : Option S, ShortRows.delta d h *
      ((Module.finrank ℚ E:ℝ) * (ShortRows.size n h:ℝ))) = rTotal d := by
  have nz (h : Option S) :
      ((Module.finrank ℚ E:ℝ) * (ShortRows.size n h:ℝ)) ≠ 0 := by
    have hm : (Module.finrank ℚ E:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    exact mul_ne_zero hm (by exact_mod_cast (show ShortRows.size n h ≠ 0 by cases h <;> simp [ShortRows.size]))
  have scalar (s : S) :
      (fun g u => ∑ i, ShortRows.orders d (some s) g u i) = d.scalar s := by
    funext g u
    change (∑ _i : Fin 1, d.scalar s g u) = d.scalar s g u
    simp
  simp_rw [ShortRows.delta, div_mul_cancel₀ _ (nz _)]
  rw [Fintype.sum_option, activeOrderSum]
  simp_rw [scalar]
  symm
  rw [← sub_eq_iff_eq_add, integratedOrderSum d.step, integratedOrderSum d.scalarStep,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← integral_sub (integrableOrderSum d.step g) (integrableOrderSum d.scalarStep g)]
  apply integral_congr_ae
  filter_upwards [d.rows.balanced g] with u hu
  have H := levels_moment (fun j => counts d.marked j g u) (finalOrders d.scalar n g u)
    (by
      intro b h
      rw [Fintype.sum_sum_type]
      exact hu b h) (fun k => (k:ℝ)) (by simp)
  rw [Fintype.sum_sum_type] at H
  simp only [finalOrders, Sum.elim_inl, Sum.elim_inr] at H
  simp only [H, ShortRows.orders, ShortRows.Idx, ShortRows.size, ShortRows.column, finalOrders,
    Sum.elim_inl, Nat.cast_sum, add_div, add_sub_cancel_right]
  rfl

end
end Erdos366.Skeleton.Neutral
