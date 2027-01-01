import DMapCheck
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
import OAI.NumberTheory.Beal.Gauss.Box

/-! Integral rows at all embeddings for the actual presentation.
The parameter t corresponds to exp H. -/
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

theorem clear_row {I : Type} [Fintype I] (a : I → F) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ i, IsIntegral ℤ ((D : F) * a i) := by
  choose z hz hi using fun i => Gauss.denominator (a i)
  refine ⟨∏ i, z i, prod_ne_zero_iff.mpr (fun i _ => hz i), fun i => ?_⟩
  obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem z (mem_univ i)
  rw [hw, Int.cast_mul, mul_comm (z i : F), mul_assoc]
  exact (isIntegral_intCast w).mul (hi i)

theorem scale_row {I : Type} [Fintype I] (a : I → F) (c : ℝ) (hc : 0 < c) :
    ∃ b : ℕ → F, (∀ t, b t ≠ 0) ∧ (∀ t i, IsIntegral ℤ (b t * a i)) ∧
      ∀ τ : F →ₐ[ℚ] ℂ, Tendsto (fun t : ℕ => (t:ℂ)⁻¹ * τ (b t)) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨D,hD,ha⟩ := clear_row a
  have hDC : (D:ℂ) ≠ 0 := by exact_mod_cast hD
  obtain ⟨u,hu⟩ := ArchApprox.approximate
    (fun _ : F →+* ℂ => (c:ℂ) / D) (by simp)
  let b : ℕ → F := fun t => (D:F) * (u t : F)
  have conv (τ : F →ₐ[ℚ] ℂ) :
      Tendsto (fun t : ℕ => (t:ℂ)⁻¹ * τ (b t)) atTop (𝓝 (c:ℂ)) := by
    have h := (hu τ.toRingHom).const_mul (D:ℂ)
    rw [mul_div_cancel₀ _ hDC] at h
    apply h.congr'
    filter_upwards with t
    simp only [b, map_mul, map_intCast, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    ring
  refine ⟨fun t => if b t = 0 then (D:F) else b t, fun t => ?_, fun t i => ?_, fun τ => ?_⟩
  · dsimp only
    split
    · exact_mod_cast hD
    · assumption
  · dsimp only
    split
    · exact ha i
    · dsimp only [b]
      rw [mul_comm (D:F), mul_assoc]
      exact (RingOfIntegers.isIntegral_coe (u t)).mul (ha i)
  · apply (conv τ).congr'
    filter_upwards [(conv τ).eventually_ne (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')] with t ht
    have hb : b t ≠ 0 := fun h => ht (by rw [h,map_zero,mul_zero])
    simp [hb]

variable
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n)

def rate (j : P) : ℝ :=
  Real.exp (B (counts d.marked j) / (Module.finrank ℚ F : ℝ)) / d.Λ

theorem rate_pos (j : P) : 0 < rate d j :=
  div_pos (Real.exp_pos _) (zero_lt_one.trans_le d.bound.1)

abbrev Residual (F : Type) [Field F] (n : ℕ) (S : Type) :=
  Coord n S → Coord n S → (F →+* ℂ) → ℂ

def Compatible (A : Residual F n S) : Prop :=
  ∀ i j σ, A i j (star σ) = conj (A i j σ)

structure RealizesScale (A : Residual F n S) (g : ℕ → Padding d) : Prop where
  packet : ∀ j (τ : F →ₐ[ℚ] ℂ),
    Tendsto (fun t : ℕ => (t:ℂ)⁻¹ * τ ((g t).scale j)) atTop (𝓝 (rate d j:ℂ))
  aux : ∀ i j (τ : F →ₐ[ℚ] ℂ),
    Tendsto (fun t : ℕ => (t:ℂ)⁻¹ * τ ((g t).aux i j)) atTop (𝓝 (A i j τ.toRingHom))

theorem integral_padding (A : Residual F n S) (ha : Compatible A) :
    ∃ g : ℕ → Padding d, RealizesScale d A g := by
  choose b hb hi hc using fun j => scale_row (d.rows.packetRows j) (rate d j) (rate_pos d j)
  choose u hu using fun i j => ArchApprox.approximate (A i j) (ha i j)
  let g : ℕ → Padding d := fun t =>
    { scale := fun j => b j t
      nz := fun j _ => hb j t
      integral := fun j _ => hi j t
      aux := fun i j => u i j t
      integralAux := fun i j => RingOfIntegers.isIntegral_coe (u i j t) }
  exact ⟨g, hc, fun i j τ => hu i j τ.toRingHom⟩

theorem padding_nonempty : Nonempty (Padding d) := by
  obtain ⟨g,_⟩ := integral_padding d (fun _ _ _ => 0) (by intro i j σ; simp)
  exact ⟨g 1⟩

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.clear_row
#print axioms Erdos366.GraphFit.scale_row
#print axioms Erdos366.GraphFit.integral_padding
#print axioms Erdos366.GraphFit.padding_nonempty
