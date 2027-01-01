import W19Kernels

namespace Erdos366.FrameCost
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage

open Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p) (L : ℕ)

/-- No independence hypothesis is needed. All three submodules are finite
even before making the integral change of coordinates. -/
theorem correction_finite (hx : x ≠ 0) (ψ : readingType (m:=m) τ q x L) :
    (corrections F u x L).FG ∧ (LinearMap.ker ψ).FG ∧
      (corrections F u x L ⊓ LinearMap.ker ψ).FG := by
  let _ := slot_free (prism p) E
  let _ := slot_finite (prism p) E
  obtain ⟨_,h⟩ := frame_refined ((prism p).R E) x hx L m
  have hv : (corrections F u x L).FG := FiniteImage.range_fg _
  have hw := target_refined τ q x hx
  exact ⟨hv,kernel_fg ψ h hw,intersection_fg ψ h hw _ hv⟩

end
end Erdos366.FrameCost
