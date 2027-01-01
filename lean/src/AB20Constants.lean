import AB20Labels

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

variable [Fintype β]

def frequencyMass {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) :=
  ∫ t in Ioi (0:ℝ), mass A q t / t

def inverseMass {p' : Nat.Primes} (A : Family p' β) (q : β → ℕ) :=
  ∫ t : ℝ, mass A q t / t^2

def valP (p' : Nat.Primes) (P : ℕ) := -Real.log ‖(P : ℂ_[p'])‖

theorem valP_nonneg (p' : Nat.Primes) (P : ℕ) : 0 ≤ valP p' P :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))

theorem valP_one (p' : Nat.Primes) : valP p' 1 = 0 := by simp [valP]

theorem depth_pos {C H : ℝ} {p' : Nat.Primes} {P : ℕ} (hc : 0 < C)
    (hh : C*(1 + valP p' P) < H) : C < H :=
  lt_of_le_of_lt (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (valP_nonneg _ _))) hh

/-- Stabilization is fixed before the floor, model, scale and precision.
Its constant and the integrals have no dependence on these choices. -/
def ScalarStable (h : Pieces A g) (C : ℝ) : Prop :=
  ∀ P : ℕ, 0 < P → ∀ H : ℝ, C * (1 + valP v.resPrime P) < H →
    (∫ u in Cells.base v.resPrime, Cells.truncation A (tag (v := v) e g) q
        (ones E β) (LinearEquiv.refl _ _) 0 P H u / u^2) =
      contacts A e g q h + inverseMass A q * valP v.resPrime P

theorem stable_exists (h : Pieces A g) : ∃ C, 0 < C ∧ ScalarStable A e g q h C := by
  obtain ⟨C,hC,hs⟩ := original_stabilization A (tag (v := v) e g) q (ones E β)
    (LinearEquiv.refl _ _) 0 (free_ones A e g h) (fun _ => le_rfl)
  refine ⟨C,hC,fun P hP H hH => ?_⟩
  rw [hs P hP H hH,pair_cost A e g q h,mul_comm]
  rfl

end
end Erdos366.Scalar
