import AA19End
import M68Tensor

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
/- A product at common height carries precisely the constant tap. -/
omit [IsGalois ℚ E] in
theorem pi_at (b' : Plane) (n : ℕ) :
    (Probe.pi (fun _ : Fin n => (Probe.tap b' : Probe Z.series I (fun _ => ModO E (p^L))))) = Probe.tap b' := by
  refine le_antisymm (Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun j =>
    BProbe.tap_map hx (fun _ y => y j)) ?_
  exact Probe.le_iff.mpr fun W x hx =>
    World.has_tap.mpr ⟨hx.typed, World.at_pi.mpr fun j =>
      (World.has_tap.mp (World.has_pi.mp hx j)).2⟩

omit [IsGalois ℚ E] in
theorem no_flag (hκ : 0 < κ) (M : Matrix (Fin 1) (Fin 1) (𝓞 E)) :
    flagRead Z I L d M (up b) (fun _ => Cells.depth (Cells.base v.resPrime) 0) = Probe.tap (up b) := by
  obtain ⟨h0,he⟩ := Gate.tensor_zero Z E hκ I L d
  have hr : unshifted Z E L d I (fun _ => 0) = Probe.tap 0 := by
    change (pack E I h0).raw = _
    rw [he,BProbe.raw_bot]
  have hz : Cells.depth (Cells.base v.resPrime) 0 = fun _ => 0 := by
    ext u
    by_cases hu : u ∈ Cells.base v.resPrime <;> simp [Cells.depth,hu]
  simp only [flagRead,hz,hr,Probe.shift_tap,zero_add,Probe.pull_tap,pi_at]

end
end Erdos366.Scalar
