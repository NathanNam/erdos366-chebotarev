import Z19Total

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
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {α β : Type} (b : Plane)

def increment (G R : Probe L I X) :=
  (G ⊔ R).cap b - G.cap b

theorem gain_defect (G R : Probe L I X) : increment b G R = R.defect G := by
  rw [increment,Probe.cap,Probe.cap,sub_sub_sub_cancel_right,Probe.defect,sup_comm]

theorem gain_diff (G R H T : Probe L I X) :
    increment b G R - increment b H T ≤ R.defect T + H.defect G := by
  rw [gain_defect,gain_defect,sub_le_iff_le_add,add_assoc,add_comm (H.defect G)]
  exact (Probe.defect_triangle R T G).trans (add_le_add le_rfl (Probe.defect_triangle T H G))

open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I₀ : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

variable {f g : ℝ → ℝ} 
    (e : E →+* ℂ_[v.resPrime]) (σ : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (A : β → Fin m → 𝓞 E) (a : ℝ) (U : List β)
local notation "Y" => (fun _ => Fin m → ModO E (v.resPrime.val ^ n))

/-- Cap difference for two whole-profile inputs in the same frame.
The directed flag error points the opposite way from the row error.
Exchange the profile pairs for the reverse estimate. -/
theorem gain_error (M : Matrix (Fin m) (Fin m) (𝓞 E)) (P : ℕ)
    {F G : β → ℝ → ℝ} {V W : Fin m → ℝ → ℝ} (hκ : 0 < κ)
    (hG : ∀ j, Fits Z n (zoomed v.resPrime κ k (G j)))
    (hF : ∀ j, Fits Z n (zoomed v.resPrime κ k (F j)))
    (hW : ∀ j, Fits Z n (zoomed v.resPrime κ d (W j)))
    (hV : ∀ j, Fits Z n (zoomed v.resPrime κ d (V j))) :
    let gain := fun W G => increment (up a) (flagRead Z I₀ n d M (up a) W)
      ((rowRead Z I₀ n k e σ q A a G U).pull (up a) (times Y P))
    gain W G - gain V F ≤ BProbe.scale Z.U I₀
      ((U.map (fun j => charge E n (G j) (F j))).sum + ∑ j, charge E n (V j) (W j)) := by
  intro gain
  rw [map_add]
  refine (gain_diff (up a) _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (Probe.defect_pull_le _ _ _ _).trans (list_charge I₀ e σ q A a U hκ hG hF)
  · exact flag_charge I₀ M (up a) hκ hV hW

end
end Erdos366.Aligned
