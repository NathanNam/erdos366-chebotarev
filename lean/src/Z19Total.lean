import Z19Charges

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

variable {f g : ℝ → ℝ} {β : Type}
    (e : E →+* ℂ_[v.resPrime]) (σ : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (A : β → Fin m → 𝓞 E) (a : ℝ) (U : List β)

theorem list_charge {F G : β → ℝ → ℝ} (hκ : 0 < κ)
    (hG : ∀ j, Fits Z n (zoomed v.resPrime κ k (G j)))
    (hF : ∀ j, Fits Z n (zoomed v.resPrime κ k (F j))) :
    (rowRead Z I n k e σ q A a G U).defect (rowRead Z I n k e σ q A a F U) ≤
      BProbe.scale Z.U I (U.map (fun j => charge E n (G j) (F j))).sum := by
  unfold rowRead
  apply fold_defect
  intro j
  refine (Probe.defect_pull_le _ _ _ _).trans ?_
  exact jet_charge I (monomial v.resPrime (branchOf (v := v) e (σ j)) (q j)) (up a)
    hκ (hG j) (hF j)

omit [IsGalois ℚ E] in
theorem flag_charge (M : Matrix (Fin m) (Fin m) (𝓞 E)) {F G : Fin m → ℝ → ℝ}
    (b : Plane) (hκ : 0 < κ)
    (hG : ∀ j, Fits Z n (zoomed v.resPrime κ d (G j)))
    (hF : ∀ j, Fits Z n (zoomed v.resPrime κ d (F j))) :
    (flagRead Z I n d M b G).defect (flagRead Z I n d M b F) ≤
      BProbe.scale Z.U I (∑ j, charge E n (G j) (F j)) := by
  unfold flagRead
  refine (Probe.defect_pull_le _ _ _ _).trans ?_
  rw [coord_defect,map_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact (Probe.defect_pull_le _ _ _ _).trans (tap_charge I E b hκ (hG j) (hF j))

end
end Erdos366.Aligned
