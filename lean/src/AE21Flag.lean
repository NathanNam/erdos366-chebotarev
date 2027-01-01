import AE21Product
import AD21End

namespace Erdos366.Primary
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

variable {r : ℕ} (X : Fin m → Fin r)
    {ε : Type} (s : List (Fin m)) (f : ε → Fin r → 𝓞 E) (w : ε → Plane) (k : List ε)
    (M : Matrix (Fin r) (Fin r) (𝓞 E)) (h : Fin r → ℝ)

omit [IsGalois ℚ E] in
theorem actual_flag {R : ℝ} (hr : (p:ℝ) ≤ R) (hκ : 0 < κ)
    (hd : L < d) (he : R*H ≤ ceiling v.resPrime L d)
    (hw : ∀ j, 0 ≤ h j) (hle : ∀ j, h j ≤ H) (hl : 0 < L)
    (hs : Lists X f w k M (fun j => up (b+h j)) (up (b+t)) s) :
    flagRead Z I L d M (up b) (fun j => Cells.depth (Cells.base v.resPrime) (h j)) =
      Prefix.graph Z.series I (up b) (up (b+t)) (dvd_refl (p^L)) (axis E X) s f w k := by
  cases L with
  | zero => omega
  | succ l =>
    have eq (j : Fin r) :=
      tensor_shift (E := E) Z I d b (h j) l hκ (hw j)
        (flat_fits Z d H _ l hr hκ hd he (hw j) (hle j))
    simp only [flagRead,eq]
    exact product_taps X _ _ f w k M _ _ s hs

end
end Erdos366.Primary
