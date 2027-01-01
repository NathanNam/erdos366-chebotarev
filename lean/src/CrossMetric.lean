import CrossPacket

/-! A finite algebraic presentation with the actual absolute metric
error small compared with the cubic scale. J is fixed before n. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
open MeasureTheory
variable [IsGalois ℚ K] {ζ u : K}

theorem nonneg_R {G : Type} [Fintype G] (q : Profile G) : 0 ≤ R q := by
  unfold R
  refine sum_nonneg fun g _ => integral_nonneg ?_
  intro u
  exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem charge {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
    (D : Inputs x y P S L n) {δ : ℝ} (hδ : 0 < δ) (hx : 1 ≤ (n:ℝ))
    (hn : growthCut (massCoeff K J) (coeff K J) 1 (δ/2) ≤ (n:ℝ))
    (hs : ∀ τ, D.HS2 τ ≤ (coeff K J * (n:ℝ))^2)
    (hr : (∑ i, R (counts D.marked i)) ≤ massCoeff K J * Module.finrank ℚ K * (n:ℝ)^2)
    (hd : |D.defect| < δ/2 * cubic K n) :
    |metricError D.build.data (metricInfinity x y n (fun _ _ _ => 0))| < δ * cubic K n := by
  have hnorm : ∀ τ, squareHS D.build.rows τ ≤ (coeff K J * (n:ℝ)^1)^2 := by
    rw [pow_one]
    exact hs
  have hl := HS_charge D.build (mass_nonneg K J) (coeff_ge K J) (half_pos hδ) hx hn hnorm hr
  let cost := Real.log D.build.Λ * (∑ i, R (counts D.marked i))
  have h₁ : cost ≤ δ/2 * cubic K n := hl
  have h₂ : 0 ≤ cost := mul_nonneg (Real.log_nonneg D.build.bound.1)
    (sum_nonneg fun i _ => nonneg_R _)
  have h₃ : metricError D.build.data (metricInfinity x y n (fun _ _ _ => 0)) =
      D.defect + cost := by
    rw [← D.defect_eq]
    change D.build.rows.logdet + cost - _ = _
    ring
  rw [h₃]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_nonneg h₂]
  linarith only [hd,h₁]

theorem metric_packet (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) (σ : K →+* ℂ)
    (d₀ : Listing (Aut K)) (hj : 0 < J) {δ : ℝ} (hδ : 0 < δ)
    (he : Even n) (hx : 1 ≤ (n:ℝ))
    (hn : growthCut (massCoeff K J) (coeff K J) 1 (δ/2) ≤ (n:ℝ)) :
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (D : Inputs (1-u) (ζ-ζ^2*u) P S L n),
      D.build.Regular ∧ D.mesh = grid ∧ D.flag.c = (1+2*ζ)/3 ∧ D.flag.d = (1-ζ)/3 ∧
      (∀ τ, D.HS2 τ ≤ (coeff K J * (n:ℝ))^2) ∧
      (∑ i, R (counts D.marked i)) ≤ massCoeff K J * Module.finrank ℚ K * (n:ℝ)^2 ∧
      |metricError D.build.data (metricInfinity (1-u) (ζ-ζ^2*u) n (fun _ _ _ => 0))| <
        δ * cubic K n := by
  have hn' : 1 ≤ n := by exact_mod_cast hx
  have hp : 0 < δ/2 * cubic K n := by
    have hf : 0 < Module.finrank ℚ K := Module.finrank_pos
    unfold cubic
    positivity
  obtain ⟨P,S,L,fp,fs,fl,D,hm,hc,hd,hs,hr,hsmall⟩ :=
    finite_packet hz hu σ d₀ hj he hn' hp
  exact ⟨P,S,L,fp,fs,fl,D,D.regular,hm,hc,hd,hs,hr,charge D hδ hx hn hs hr hsmall⟩

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms charge
#print axioms metric_packet
