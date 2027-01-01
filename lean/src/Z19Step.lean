import Y19Orders
import R68Aligned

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
open Erdos366.Jets
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

theorem cancel_step (A : Set ℝ) (x : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun u => level ((fun t => c*t) '' A) (c*x) (c*u)) = level A x := by
  funext u
  by_cases hu : u ∈ A
  · rw [level,indicator_of_mem (mem_image_of_mem _ hu),level,indicator_of_mem hu,
      mul_div_mul_left _ _ hc.ne']
  · have h : c*u ∉ (fun t => c*t) '' A := by
      rintro ⟨y,hy,hy'⟩
      exact hu (mul_left_cancel₀ hc.ne' hy' ▸ hy)
    rw [level,indicator_of_notMem h,level,indicator_of_notMem hu]

/-- The original profile on the shifted piece, before changing root. -/
def shifted (q : Nat.Primes) (r : ℤ) (A : Set ℝ) (x : ℝ) :=
  level ((fun t => (q.val:ℝ)^r*t) '' A) ((q.val:ℝ)^r*x)

theorem aligned_jet (r : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {X : ℝ} (he : X ∈ Icc 0 (ceiling v.resPrime (l+1) d)) (b : Plane) :
    literalJet Z I (l+1) d ((slotXi (prism v.resPrime) r g)^j) b (level s X) =
      ((jetProbe B I r g j he).raw.shift b).pull b (overLit Z E (l+1)) := by
  rw [base_shift,pull_shift_zero]
  rfl

theorem local_step (r : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {D : ℕ} (hD : (D:ℤ) = (d:ℤ)+r)
    {X : ℝ} (he : X ∈ Icc 0 (ceiling v.resPrime (l+1) d)) (b : Plane) :
    literalJet Z I (l+1) D (monomial v.resPrime g j) b (shifted v.resPrime r s X) =
      ((jetProbe B I r g j he).raw.shift b).pull b (overLit Z E (l+1)) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [Rho.align Z I g (l+1) d D r hD,shifted,cancel_step s X (zpow_pos hp r)]
  exact aligned_jet B I r g j he b

end
end Erdos366.Aligned
