import AD21Tap
import AD21Identity

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

omit [IsGalois ℚ E] in
theorem flat_flag (l : ℕ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Columns.Fits Z (l+1) (zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t))) :
    flagRead Z I (l+1) d (1 : Matrix (Fin m) (Fin m) (𝓞 E)) (up b)
      (fun _ => Cells.depth (Cells.base v.resPrime) t) = Probe.tap (up (b+t)) := by
  simp only [flagRead,tensor_shift (E := E) Z I d b t l hκ ht hf,
    prod_tap,flag_one]
  exact floor_pull I _ _ (Probe.tap_mono (by simp [ht]))

theorem flat_fits (l : ℕ) {R : ℝ} (hr : (p:ℝ) ≤ R) (hκ : 0 < κ)
    (hd : l+1 < d) (he : R*H ≤ ceiling v.resPrime (l+1) d)
    (ht : 0 ≤ t) (hle : t ≤ H) :
    Columns.Fits Z (l+1) (zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t)) := by
  have hR := (zero_le_one.trans (prime_gt v.resPrime).le).trans hr
  have hx := mul_nonneg hR (ht.trans hle)
  apply fits_energy Z hκ hd ⟨hx,he⟩ (depth_window (Cells.base_band v.resPrime) ht)
  intro z _
  by_cases hz : z ∈ Cells.base v.resPrime
  · rw [Cells.depth,indicator_of_mem hz]
    exact mul_le_mul (hz.2.le.trans hr) hle ht hR
  · rw [Cells.depth,indicator_of_notMem hz,mul_zero]
    exact hx

end
end Erdos366.Depth
