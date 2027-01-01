import SK149End
import FitComplete
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Erdos366.DMap
variable (t : (E →ₐ[ℚ] ℂ) → P → ℝ)

omit [IsGalois ℚ E] in
theorem weightedScale (ht : d.positiveBound t) (G : ℕ → Padding d)
    (i : ↥d.positiveMass) (τ : E →ₐ[ℚ] ℂ)
    (h : Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)) : ℂ) * τ ((G k).scale i.val))
      atTop (𝓝 ((Real.exp (scaledMass d (.inl i)) * t τ i.val : ℝ) : ℂ))) :
    Tendsto (fun k : ℕ => Real.exp (-(k:ℝ) - scaledMass d (.inl i)) *
      ‖τ ((G k).scale i.val)‖) atTop (𝓝 (t τ i.val)) := by
  have q := h.norm.div_const (Real.exp (scaledMass d (.inl i)))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _)
    (ht.1 τ i.val i.property)),mul_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne'] at q
  apply q.congr'
  filter_upwards with k
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_sub,div_mul_eq_mul_div]

omit [IsGalois ℚ E] in
theorem weightedColumn (G : Padding d) (τ : E →ₐ[ℚ] ℂ)
    (w : Coord n S → ℂ) (k : ℕ) :
    Real.exp (-2 * (k:ℝ)) * graphSq d G τ w =
      2 * (∑ j, ‖(Real.exp (-(k:ℝ)) : ℂ) * w j‖^2) +
      (∑ i, ‖∑ j, ((Real.exp (-(k:ℝ)) : ℂ) * τ (G.aux i j)) * w j‖^2) +
      ∑ i ∈ d.positiveMass,
        Real.exp (-2 * B (counts d.marked i) / (Module.finrank ℚ E : ℝ)) *
          ‖((Real.exp (-(k:ℝ)) : ℂ) * τ (G.scale i)) * ∑ j, τ (d.rows.packetRows i j) * w j‖^2 := by
  let z : ℂ := Real.exp (-(k:ℝ))
  have e : Real.exp (-2 * (k:ℝ)) = ‖z‖ ^ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add]
    congr 1
    ring
  have aux (i : Coord n S) :
      ‖∑ j, (Real.exp (-(k:ℝ)) : ℂ) * τ (G.aux i j) * w j‖^2 =
        ‖z‖^2 * ‖∑ j, τ (G.aux i j) * w j‖^2 := by
    simp only [z,mul_assoc, ← Finset.mul_sum,norm_mul,mul_pow]
  have packet (i : P) :
      (∑ j, τ (G.scale i * d.rows.packetRows i j) * w j) =
      τ (G.scale i) * ∑ j, τ (d.rows.packetRows i j) * w j := by
    simp only [map_mul,Finset.mul_sum,mul_assoc]
  rw [e]
  simp only [graphSq,packet,aux]
  simp only [z,norm_mul,mul_pow]
  simp only [mul_add, Finset.mul_sum, mul_left_comm, mul_comm, mul_assoc]

theorem weightedNorm (m a : ℝ) (z : ℂ) :
    Real.exp (-2 * m) * ‖((Real.exp m * a : ℝ) : ℂ) * z‖^2 = a^2 * ‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,
    sq (Real.exp _),← Real.exp_add,← mul_assoc,← mul_assoc,← Real.exp_add,
    show -2 * m + (m + m) = 0 by ring,Real.exp_zero,one_mul]

omit [IsGalois ℚ E] in
theorem weightedForms (A : Residual E n S) (G : ℕ → Padding d)
    (hs : ∀ (i : ↥d.positiveMass) (τ : E →ₐ[ℚ] ℂ),
      Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)) : ℂ) * τ ((G k).scale i.val))
        atTop (𝓝 ((Real.exp (scaledMass d (.inl i)) * t τ i.val : ℝ) : ℂ)))
    (ha : ∀ i j (τ : E →ₐ[ℚ] ℂ),
      Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)) : ℂ) * τ ((G k).aux i j))
        atTop (𝓝 (A i j τ.toRingHom)))
    (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) :
    Tendsto (fun k : ℕ => Real.exp (-2 * (k:ℝ)) * graphSq d (G k) τ w)
      atTop (𝓝 ((∑ i, ‖∑ j, A i j τ.toRingHom * w j‖^2) +
        ∑ i ∈ d.positiveMass, (t τ i)^2 * ‖∑ j, τ (d.rows.packetRows i j) * w j‖^2)) := by
  simp only [weightedColumn]
  have he : Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)) : ℂ)) atTop (𝓝 0) := by
    simpa [Real.exp_neg,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).ofReal
  have h0 : Tendsto (fun k : ℕ => 2 * ∑ j, ‖(Real.exp (-(k:ℝ)) : ℂ) * w j‖^2)
      atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum univ fun j _ =>
      ((he.mul_const (w j)).norm.pow 2)).const_mul (2:ℝ)
  rw [← zero_add (∑ i, ‖∑ j, A i j τ.toRingHom * w j‖^2)]
  refine Tendsto.add (h0.add (tendsto_finsetSum univ fun i _ => ?_))
    (tendsto_finsetSum _ fun i hi => ?_)
  · exact (tendsto_finsetSum univ fun j _ => (ha i j τ).mul_const (w j)).norm.pow 2
  · rw [mul_div_assoc, ← weightedNorm (B (counts d.marked i) / (Module.finrank ℚ E : ℝ))]
    exact (((hs ⟨i,hi⟩ τ).mul_const (∑ j, τ (d.rows.packetRows i j) * w j)).norm.pow 2).const_mul _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weightedScale
#print axioms Erdos366.Skeleton.Neutral.weightedColumn
#print axioms Erdos366.Skeleton.Neutral.weightedNorm
#print axioms Erdos366.Skeleton.Neutral.weightedForms
