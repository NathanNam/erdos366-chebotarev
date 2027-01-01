import SK184TileData
import SK184CoverSplit
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.PrismConstruction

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

/-- All bands in the dependent family can be tested at one common scale. -/
theorem tileScale184 (p : Nat.Primes) (t : ℝ) (D : ∀ σ, ι σ → Band) :
    ∃ k > 0, ∀ σ i, t * (D σ i).hi ≤ k * Real.log p.val := by
  let r (j : Σ σ, ι σ) := t * (D j.1 j.2).hi / Real.log p.val
  obtain ⟨M,hM⟩ := (Set.finite_range r).bddAbove
  refine ⟨max 1 M,lt_max_of_lt_left zero_lt_one,fun σ i => ?_⟩
  exact (div_le_iff₀ (prime_log_pos _)).mp
    ((hM (Set.mem_range_self (f := r) ⟨σ,i⟩)).trans (le_max_right ..))

/-- At a split place the lower jets realize the full residue tap from
the separate covers. The lower bound is independent of their lengths. -/
theorem tileLower184 [Profiles] [IsGalois ℚ K]
    (P : System K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hfrob : frob v = 1)
    (hc : ∀ σ, Covers v.resPrime (D σ)) [NeZero v.resPrime.val] :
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
  have h := coversSplit184 (Jets.lower K (Jets.prisms K)) hk hu hfrob ht hc low
    ((seesTile184 hx.assigns).mp hx)
  simpa [tileRep184] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileScale184
#print axioms Erdos366.Skeleton.Neutral.tileLower184
