import FitRounding

/-! Convergence of actual graph quadratic forms, including moving columns.
Both copies of the identity disappear and the B-dependent coefficients cancel. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}


def limitSq (A : Residual F n S) (τ : F →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) : ℝ :=
  (∑ i, ‖∑ j, A i j τ.toRingHom * w j‖^2) +
    ∑ i ∈ d.positiveMass,
      d.Λ⁻¹^2 * ‖∑ j, τ (d.rows.packetRows i j) * w j‖^2

theorem scaled_column (G : Padding d) (τ : F →ₐ[ℚ] ℂ)
    (w : Coord n S → ℂ) (t : ℕ) :
    graphSq d G τ (fun j => (t : ℂ)⁻¹ * w j) =
      2 * (∑ j, ‖(t:ℂ)⁻¹ * w j‖^2) +
      (∑ i, ‖∑ j, ((t:ℂ)⁻¹ * τ (G.aux i j)) * w j‖^2) +
      ∑ i ∈ d.positiveMass,
        Real.exp (-2 * B (counts d.marked i) / (Module.finrank ℚ F : ℝ)) *
          ‖((t:ℂ)⁻¹ * τ (G.scale i)) * ∑ j, τ (d.rows.packetRows i j) * w j‖^2 := by
  unfold graphSq
  simp only [map_mul, mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem norm_rate (j : P) (z : ℂ) :
    Real.exp (-2 * B (counts d.marked j) / (Module.finrank ℚ F : ℝ)) *
      ‖(rate d j:ℂ) * z‖^2 = d.Λ⁻¹^2 * ‖z‖^2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rate_pos d j),
    mul_pow, ← mul_assoc]
  unfold rate
  rw [div_pow, sq (Real.exp _), ← Real.exp_add, ← mul_div_assoc, ← Real.exp_add]
  rw [show -2 * B (counts d.marked j) / (Module.finrank ℚ F : ℝ) +
    (B (counts d.marked j) / (Module.finrank ℚ F : ℝ) +
     B (counts d.marked j) / (Module.finrank ℚ F : ℝ)) = 0 by ring]
  rw [Real.exp_zero, one_div, inv_pow]

theorem graph_limit (h : RealizesScale d A g) (τ : F →ₐ[ℚ] ℂ)
    (w : ℕ → Coord n S → ℂ) (v : Coord n S → ℂ)
    (hw : ∀ j, Tendsto (fun t => w t j) atTop (𝓝 (v j))) :
    Tendsto (fun t : ℕ => graphSq d (g t) τ (fun j => (t:ℂ)⁻¹ * w t j))
      atTop (𝓝 (limitSq d A τ v)) := by
  simp only [scaled_column,limitSq]
  have ht : Tendsto (fun t : ℕ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have h0 : Tendsto (fun t : ℕ => 2 * (∑ j, ‖(t:ℂ)⁻¹ * w t j‖^2)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun j _ =>
      ((ht.mul (hw j)).norm.pow 2)).const_mul (2:ℝ)
  rw [← zero_add (∑ i, ‖∑ j, A i j τ.toRingHom * v j‖^2)]
  refine Tendsto.add (h0.add (tendsto_finsetSum univ fun i _ => ?_))
    (tendsto_finsetSum _ fun i _ => ?_)
  · exact (tendsto_finsetSum univ fun j _ =>
      (h.aux i j τ).mul (hw j)).norm.pow 2
  · rw [← norm_rate]
    exact (((h.packet i τ).mul (tendsto_finsetSum univ fun j _ =>
      (hw j).const_mul (τ (d.rows.packetRows i j)))).norm.pow 2).const_mul _

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.scaled_column
#print axioms Erdos366.GraphFit.norm_rate
#print axioms Erdos366.GraphFit.graph_limit
