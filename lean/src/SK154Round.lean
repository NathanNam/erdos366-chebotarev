import SK149End
import FitRounding

/-! Integral padding for weights varying with the embedding. All rows and
auxiliary entries use the same integer approximation to exp k. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology ComplexConjugate
open NumberField Filter OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.DMap Erdos366.GraphFit
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E]

/-- Change from the integer dilation used by lattice approximation to the
real dilation used by the graph comparison. -/
private theorem expReindex {b : ℕ → ℂ} {z : ℂ}
    (h : Tendsto (fun r : ℕ => (r:ℂ)⁻¹ * b r) atTop (𝓝 z)) :
    Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)):ℂ) * b ⌊Real.exp (k:ℝ)⌋₊)
      atTop (𝓝 z) := by
  let f (k : ℕ) := ⌊Real.exp (k:ℝ)⌋₊
  have he : Tendsto (fun k : ℕ => Real.exp (k:ℝ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop := tendsto_nat_floor_atTop.comp he
  have hr : Tendsto (fun k => (f k:ℝ) / Real.exp (k:ℝ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp he
  have hc := hr.ofReal.mul (h.comp hf)
  rw [Complex.ofReal_one, one_mul] at hc
  apply hc.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk
  have hk' : (f k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp_apply, Real.exp_neg, Complex.ofReal_inv, Complex.ofReal_div,
    Complex.ofReal_natCast]
  change (f k:ℂ) / _ * ((f k:ℂ)⁻¹ * b (f k)) = _ * b (f k)
  rw [div_eq_mul_inv, mul_comm (f k:ℂ), mul_assoc, mul_inv_cancel_left₀ hk']

/-- One integral packet row with a different positive target at each
embedding, equal at the two embeddings of every conjugate pair. -/
private theorem weightedRow {I : Type} [Fintype I] (a : I → E)
    (c : (E →ₐ[ℚ] ℂ) → ℝ) (hc : ∀ τ, 0 < c τ)
    (hs : ∀ τ τ' : E →ₐ[ℚ] ℂ, (∀ x, τ' x = star (τ x)) → c τ' = c τ) :
    ∃ b : ℕ → E, (∀ r, b r ≠ 0) ∧ (∀ r i, IsIntegral ℤ (b r * a i)) ∧
      ∀ τ : E →ₐ[ℚ] ℂ, Tendsto (fun r : ℕ => (r:ℂ)⁻¹ * τ (b r)) atTop (𝓝 (c τ:ℂ)) := by
  obtain ⟨D,hD,ha⟩ := clear_row a
  have hDC : (D:ℂ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨u,hu⟩ := ArchApprox.approximate
    (fun σ : E →+* ℂ => (c σ.toRatAlgHom:ℂ) / D) (by
      intro σ
      rw [hs σ.toRatAlgHom (star σ).toRatAlgHom (fun _ => rfl)]
      simp)
  let b : ℕ → E := fun r => (D:E) * (u r : E)
  have conv (τ : E →ₐ[ℚ] ℂ) :
      Tendsto (fun r : ℕ => (r:ℂ)⁻¹ * τ (b r)) atTop (𝓝 (c τ:ℂ)) := by
    have h := (hu τ.toRingHom).const_mul (D:ℂ)
    rw [mul_div_cancel₀ _ hDC] at h
    apply h.congr'
    filter_upwards with r
    simp only [b, map_mul, map_intCast, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    ring
  refine ⟨fun r => if b r = 0 then (D:E) else b r, fun r => ?_, fun r i => ?_, fun τ => ?_⟩
  · dsimp only
    split
    · exact_mod_cast hD
    · assumption
  · dsimp only
    split
    · exact ha i
    · dsimp only [b]
      rw [mul_comm (D:E), mul_assoc]
      exact (RingOfIntegers.isIntegral_coe (u r)).mul (ha i)
  · apply (conv τ).congr'
    filter_upwards [(conv τ).eventually_ne
      (show (c τ:ℂ) ≠ 0 by exact_mod_cast (hc τ).ne')] with r hr
    have hb : b r ≠ 0 := fun h => hr (by rw [h,map_zero,mul_zero])
    simp [hb]

variable {x y : E} {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (t : (E →ₐ[ℚ] ℂ) → P → ℝ)

/-- Integral padding for a compatible residual matrix and arbitrary
admissible packet weights. No positivity is needed on inactive slots. -/
theorem weightedRounding (ht : d.positiveBound t) (A : Residual E n S) (ha : Compatible A) :
    ∃ G : ℕ → Padding d,
      (∀ (i : ↥d.positiveMass) (τ : E →ₐ[ℚ] ℂ),
        Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)):ℂ) * τ ((G k).scale i.val))
          atTop (𝓝 ((Real.exp (scaledMass d (.inl i)) * t τ i.val : ℝ):ℂ))) ∧
      ∀ i j (τ : E →ₐ[ℚ] ℂ),
        Tendsto (fun k : ℕ => (Real.exp (-(k:ℝ)):ℂ) * τ ((G k).aux i j))
          atTop (𝓝 (A i j τ.toRingHom)) := by
  let rateAt (j : P) (τ : E →ₐ[ℚ] ℂ) :=
    if h : j ∈ d.positiveMass then Real.exp (scaledMass d (.inl ⟨j,h⟩)) * t τ j else 1
  have pos (j : P) (τ : E →ₐ[ℚ] ℂ) : 0 < rateAt j τ := by
    dsimp only [rateAt]
    split
    · next h => exact mul_pos (Real.exp_pos _) (ht.1 τ j h)
    · exact one_pos
  have symm (j : P) (τ τ' : E →ₐ[ℚ] ℂ) (h : ∀ x, τ' x = star (τ x)) :
      rateAt j τ' = rateAt j τ := by
    by_cases hj : j ∈ d.positiveMass
    · simp only [rateAt, dite_eq_left hj, ht.2.1 τ τ' h j hj]
    · simp only [rateAt, dite_eq_right hj]
  choose b hb hi hc using fun j =>
    weightedRow (d.rows.packetRows j) (rateAt j) (pos j) (symm j)
  choose u hu using fun i j => ArchApprox.approximate (A i j) (ha i j)
  let g : ℕ → Padding d := fun r =>
    { scale := fun j => b j r
      nz := fun j _ => hb j r
      integral := fun j _ => hi j r
      aux := fun i j => u i j r
      integralAux := fun i j => RingOfIntegers.isIntegral_coe (u i j r) }
  refine ⟨fun k => g ⌊Real.exp (k:ℝ)⌋₊, ?_, ?_⟩
  · intro i τ
    have h := expReindex (b := fun r => τ (b i.val r)) (hc i.val τ)
    rw [show rateAt i.val τ = _ from dite_eq_left i.property] at h
    exact h
  · intro i j τ
    exact expReindex (b := fun r => τ (u i j r)) (hu i j τ.toRingHom)

end
end Erdos366.Skeleton.Neutral

#print axioms Erdos366.Skeleton.Neutral.weightedRounding
