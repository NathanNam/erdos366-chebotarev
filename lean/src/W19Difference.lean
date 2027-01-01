import W19Encode
import W19Finite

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

/-- Both correction spaces are computed in the same integral basis.
Their common ambient multiplicity does not enter the difference. -/
theorem encoded_difference (hx : x ≠ 0) (ψ : readingType (m:=m) τ q x L)
    (hψ : reads τ q P a x L ψ) :
    let V := encode (corrections F u x L)
    let W := encode (LinearMap.ker ψ)
    V.FG ∧ W.FG ∧
    dlength p x L (((Fin m × Over.Ix E) → Trunc p x L) ⧸ (V ⊓ W)) - dlength p x L (((Fin m × Over.Ix E) → Trunc p x L) ⧸ V) =
      nu p x * ∑ i, (q i : ℝ) - finiteCost τ q P a F u x := by
  obtain ⟨hv,hw,hi⟩ := correction_finite τ q F u x L hx ψ
  obtain ⟨h₁,h₂⟩ := difference τ q P a F u x L hx ψ hψ
  refine ⟨encode_fg hv,encode_fg hw,?_⟩
  rw [← encode_inf,encode_length hx _ hi,encode_length hx _ hv]
  exact h₁.trans h₂

end
end Erdos366.FrameCost
