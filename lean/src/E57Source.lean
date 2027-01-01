import E57Edge
import E57SupportGroup
import E57Rename
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι] (ρ : ι → ℝ) (e : n → ι)
variable (ds : List (Node (ι → ℂ) n))
  (hds : ∀ d ∈ ds, ∃ j, d.rot = rotateRow ρ j)

open scoped MatrixOrder ComplexOrder
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]

include hds in
/-- Spectral 4357–4402. Choose the three polynomial matrices before the
tail input, the local input and all changes of suffix translations.
The variable type is the current edge and its suffix. -/
theorem one_edge (l : n → ℝ) {U L L' G K : Matrix n n ℂ}
    (gp : G.PosDef) (ks : K.IsSymm)
    (pd : (G - Kᴴ * (G.map star)⁻¹ * K).PosDef)
    (gu : G = Uᴴ⁻¹ * U⁻¹) (gl : Lᴴ * L = G - Kᴴ * (G.map star)⁻¹ * K)
    (hL : IsUnit L'.det)
    (hi : Function.Injective l)
    (hu : ∀ k r, U k r ≠ 0 → l k ≤ l r) (hl : ∀ t i, L' t i ≠ 0 → l i ≤ l t)
    (hr : ∀ i, (Real.exp (ρ (e i)) : ℂ) = U i i * L' i i)
    (v : NumberField.FinitePlace F) (σ : F →+* ℂ) {ε : ℝ} (he : 0 < ε) :
    let C := Uᵀ * K * U
    let τ := σ.comp (atPlace v).subtype
    ∃ A P Q, Models ρ e ds l U L' C τ ε A P Q ∧
      ∀ ds' : List (Node (ι → ℂ) n), Same ds' ds →
      ∀ w a : n → ℂ, ∀ z ∈ disk ρ,
        let Λ := rotateRow ρ e z
        let B := core ρ e ds C z
        let V := diagonal (z ∘ e)
        let s := L'⁻¹ *ᵥ (run w z ds').W
        let d := from_factors (rotateRow ρ e) gp ks pd gu gl a
        L⁻¹ *ᵥ (run w z (d :: ds')).W =
          a + (V + transmission U L' C B Λ V) *ᵥ s +
            direct U C B Λ *ᵥ a + conjugate U B Λ *ᵥ star a := by
  intro C τ
  have hc : ‖C‖ < 1 := (node_factors gp ks pd gu gl).2.1
  obtain ⟨A,P,Q,h⟩ := edge_dense ρ e ds hds l hi hu hl hr hc τ (integral_dense v σ) he
  refine ⟨A,P,Q,h,?_⟩
  intro ds' hs w a z hz Λ B V s d
  have hx := same_run w 0 z hs
  have ht := transfer_run gp ks pd gu gl a (rotateRow ρ e) z L' hL w ds'
    (rows_same ρ ds hds hs hz) (row_disk ρ e hz)
  dsimp only at ht
  rw [hx] at ht
  rw [transmission,add_sub_cancel]
  exact ht
end
end Erdos366.Edge
