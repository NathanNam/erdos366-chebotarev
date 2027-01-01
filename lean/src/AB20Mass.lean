import AB20Order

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

/-- Both mass normalizations as sums over original band pieces. -/
theorem masses {p' : Nat.Primes} (A : Family p' β) :
    frequencyMass A q = ∑ i, (q i:ℝ) * ∫ t in A.active i, (1:ℝ) / t := by
  exact (linear_sum A.active A.band (fun i => (q i:ℝ))).2

theorem squared {p' : Nat.Primes} (A : Family p' β) :
    inverseMass A q = ∑ i, (q i:ℝ) * ∫ t in A.active i, (1:ℝ) / t^2 := by
  refine (order_integral A.active A.band q).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [width_eq (A.band i)]

/-- Both normalizations vanish on empty support. This is independent
of which labels were used for the zero profile. -/
theorem empty_values {p' : Nat.Primes} (A : Family p' β)
    (he : ∀ i, A.active i = ∅) :
    frequencyMass A q = 0 ∧ inverseMass A q = 0 ∧ peak A q P = 0 := by
  have hs : losses A q P = {0} := by
    ext t
    simp [losses,he]
  simp [masses,squared,peak,hs,he]

omit [Fintype β] in
/-- In particular, the order comparison at equal depth includes the
case of every integer prime to p. -/
theorem coprime_peak {p' : Nat.Primes} (A : Family p' β)
    (hu : ¬ p'.val ∣ P) : peak A q P = 0 := by
  apply peak_zero
  have hn : ‖(P:ℂ_[p'])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p'] ℂ_[p'])]
    exact (PadicComplex.norm_extends' p' (P : ℚ_[p'])).trans
      (Padic.norm_natCast_eq_one_iff.mpr (p'.property.coprime_iff_not_dvd.mpr hu))
  simp [valP,hn]

end
end Erdos366.Scalar
