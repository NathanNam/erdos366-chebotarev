import AB20Transfer
import AB20Quotient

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
open OAI.NumberTheory.Beal.Jets
variable {m : ℕ} [NeZero m] [NeZero P]

omit [NeZero P] [NeZero m] [NumberField E] [IsGalois ℚ E] in
theorem mod_kernel (h : P ∣ m) (y : ModO E m) :
    OAI.NumberTheory.Beal.Jets.reduce h y = 0 ↔ ∃ x, P • x = y := by
  constructor
  · obtain ⟨t,rfl⟩ := modO_surjective y
    rw [reduce_modO,modO_eq_zero]
    rintro ⟨w,rfl⟩
    exact ⟨modO m w,by rw [map_mul,map_natCast,nsmul_eq_mul]⟩
  · rintro ⟨x,rfl⟩
    rw [map_nsmul,ModO.smul_self]

/-- Remove the actual depth-H residue prefix on the common input.
No coprimality between P and p, or positive valuation, is needed. -/
theorem meet_cost (hm : p^L ∣ m) (h : P ∣ m) (hκ : 0 < κ) (hH : 0 ≤ H) :
    let J := onMod Z I A e g q L d b U H hm
    (J ⊓ residue Z I E b H h).cap (up b) =
      J.cap (up b) - (J.pull (up b) (times (fun _ => ModO E m) P)).cap (up b) := by
  intro J
  refine prefix_formula (up b) (up (b+H)) (P • AddMonoidHom.id (ModO E m))
    (OAI.NumberTheory.Beal.Jets.reduce h).toAddMonoidHom J (onMod_upper Z I A e g q L d b U H hm hκ hH)
    (by simp [hH]) (surj_reduce h) ?_ ?_
  · exact fun y => (mod_kernel P h y).mp
  · exact fun x => (mod_kernel P h _).mpr ⟨x,rfl⟩

end
end Erdos366.Scalar
