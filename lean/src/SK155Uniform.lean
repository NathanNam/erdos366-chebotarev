import SK155UniformEval

/-! Uniform metric comparison along any realization. The limits on fixed
columns in Realizes are sufficient thanks to finite polarization. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6600

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

theorem rawQ_smul (b : Stage d) (τ : E →ₐ[ℚ] ℂ) (c : ℂ) (w : Coord n S → ℂ) :
    rawQ d b τ (c • w) = ‖c‖^2 * rawQ d b τ w := by
  have aux (f : Coord n S → ℂ) :
      ‖∑ j, f j * (c * w j)‖^2 = ‖c‖^2 * ‖∑ j, f j * w j‖^2 := by
    rw [← mul_pow, ← norm_mul, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [rawQ, Pi.smul_apply, smul_eq_mul, aux]
  simp only [norm_mul, mul_pow, mul_add, mul_sum, mul_left_comm, mul_comm]

theorem rawQ_graphSquare (b : Stage d) (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) :
    rawQ d b τ w = graphSquare d b τ (unhexCol w) := by
  have unit (j : Coord n S) :
      (∑ i, τ (if j = i then (1:E) else 0) * w i) = w j := by simp
  unfold graphSquare rawQ
  simp_rw [stageEvalHex, hex_unhex, unit]
  exact add_comm _ _

variable (W : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (s : ℕ → Stage d)

/-- Joint convergence, derived from fixed-column convergence only. -/
theorem rawJoint (h : Realizes d W Y t s) (τ : E →ₐ[ℚ] ℂ) (v : Coord n S → ℂ) :
    Tendsto (fun z : ℕ × (Coord n S → ℂ) =>
      Real.exp (-2 * (z.1:ℝ)) * rawQ d (s z.1) τ z.2)
      (atTop ×ˢ 𝓝 v) (𝓝 (qHex v)) := by
  refine Polar.joint (fun k w => Real.exp (-2 * (k:ℝ)) * rawQ d (s k) τ w)
    qHex (fun k w => ?_) (fun w => ?_) v
  · exact Polar.rebuild (Real.exp (-2 * (k:ℝ))) (fun i => Real.exp (-2 * scaledMass d i))
      (fun i j => τ ((s k).rows i j : E)) w
  · simp_rw [rawQ_graphSquare]
    exact h.forms τ (unhexCol w)

/-- Sphere compactness and homogeneity give one relative estimate for all
columns, including columns chosen after the stage. -/
theorem rawUniform (h : Realizes d W Y t s) (τ : E →ₐ[ℚ] ℂ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ w : Coord n S → ℂ,
      |Real.exp (-2 * (k:ℝ)) * rawQ d (s k) τ w - qHex w| ≤ ε * qHex w := by
  intro ε hε
  let U := Metric.sphere (0 : Coord n S → ℂ) 1
  have hc : IsCompact U := isCompact_sphere _ _
  have hu : ∀ᶠ k : ℕ in atTop, ∀ w ∈ U,
      |Real.exp (-2 * (k:ℝ)) * rawQ d (s k) τ w - qHex w| < ε * qHex w := by
    have hevt : ∀ᶠ z : ℕ × (Coord n S → ℂ) in atTop ×ˢ 𝓝ˢ U,
        |Real.exp (-2 * (z.1:ℝ)) * rawQ d (s z.1) τ z.2 - qHex z.2| < ε * qHex z.2 := by
      rw [hc.prod_nhdsSet_eq_biSup]
      simp only [eventually_iSup]
      intro v hv
      have hv0 : v ≠ 0 := by
        intro e
        simp [U,e] at hv
      have h1 := rawJoint d W Y t s h τ v
      have h2 := (qHex_cont (n:=n) (S:=S)).continuousAt (x:=v) |>.tendsto.comp
        (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 v))
      exact ((h1.sub h2).abs.eventually_lt (h2.const_mul ε)
        (by rw [sub_self,abs_zero]; exact mul_pos hε (qHex_pos v hv0)))
    exact hevt.curry.mono fun _ hh => hh.self_of_nhdsSet
  filter_upwards [hu] with k hk
  intro w
  by_cases hw : w = 0
  · subst w
    simp [rawQ,qHex,dualSquare,unhex_apply]
  let z : ℂ := (‖w‖:ℂ)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hw))
  have hm : z • w ∈ U := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp [z,hw]
  have h3 := hk (z • w) hm
  rw [rawQ_smul, qHex_smul, mul_left_comm (Real.exp _) (‖z‖^2),
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm ε] at h3
  exact le_of_lt ((mul_lt_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mp h3)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawQ_smul
#print axioms Erdos366.Skeleton.Neutral.rawQ_graphSquare
#print axioms Erdos366.Skeleton.Neutral.rawJoint
#print axioms Erdos366.Skeleton.Neutral.rawUniform
