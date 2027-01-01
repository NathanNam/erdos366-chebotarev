import AF21Contacts

namespace Erdos366.Fibres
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

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

open Erdos366.Depth
open Erdos366.Primary

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

variable [Fintype β]

/-- The cell correction equals precisely the sum of the individual
6.20 contact integrals on the original profiles, including empty ones. -/
theorem scalar_contacts (h : Separate A g pos) :
    scalar_sum A (tag (v := v) e g) q pos = contact_total A e g q pos h := by
  unfold contact_total
  simp_rw [one_contact A e g q pos h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (a : Fin m) (_ : a ∈ Finset.univ) :
      IntegrableOn (fun u => portion e g q pos i.val a / u^2) (piece monochrome i) :=
    band_integrable (band_piece measurable_mono i) _ continuous_const
  rw [← integral_finsetSum _ hi]
  refine setIntegral_congr_fun (band_piece measurable_mono i).measurable (fun u _ => ?_)
  rw [← Finset.sum_div]
  rfl

end
end Erdos366.Fibres
