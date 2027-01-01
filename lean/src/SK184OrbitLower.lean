import SK184TileLower
import SK184CoverOrbit

namespace Erdos366.Skeleton.Neutral
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8200

variable {K : Type} [Field K] [NumberField K]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {ι : Gal(K/ℚ) → Type} [∀ σ, Fintype (ι σ)]
  {I : Sector} {t : ℝ} {D : ∀ σ, ι σ → Band}

/-- Orbit-width covers recover the same full residue tap at every
place away from the discriminant. The testing scale uses all conjugates,
with no synchronization of their bands. -/
theorem orbitLower184 [Profiles] [IsGalois ℚ K]
    (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1)
    (hc : ∀ σ, CoversOrbit184 v.resPrime (Nat.card (Gal(K/ℚ))) (D σ)) [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * Real.log v.resPrime.val ≤
      P.C.cost (tile184 I t D v.resPrime.val) := by
  obtain ⟨k,hk,low⟩ := tileScale184 v.resPrime t D
  apply le_trans _ (P.dom v hk (by simp [tile184, Test.Pure, Win.marker]))
  transfer_price P.W_transfer v hk
  intro L
  have he : I.mass * t * Module.finrank ℚ K * Real.log v.resPrime.val =
      I.mass * t * Real.log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have h := coversOrbit184 (Jets.lower K (Jets.prisms K)) hk hu ht hc low
    ((seesTile184 hx.assigns).mp hx)
  simpa [tileRep184] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbitLower184
