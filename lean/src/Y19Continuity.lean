import Y19Real

namespace Erdos366.Bands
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
variable {ι : Type} [Fintype ι] {m : ℕ}
    {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → 𝓞 E) (F : Coordinates p E m)
open scoped Classical

theorem realLipschitz :
    LipschitzWith (orderSum q).toNNReal (Function.uncurry (realCost τ q P a F)) := by
  have h := (signed_laws τ q (padFlag ι F) _
    (pad_independent τ P (fun i j => (a i j : E)))).2.2.1
  have ht : LipschitzWith 1 (fun z : (Fin m → ℝ) × ℝ => joinVec z.1 (fun _ : ι => z.2)) := by
    apply LipschitzWith.of_dist_le_mul
    intro z y
    rw [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    rw [Prod.dist_eq]
    unfold joinVec
    cases (Fintype.equivFin (Fin m ⊕ ι)).symm j with
    | inl k => exact (dist_le_pi_dist _ _ k).trans (le_max_left ..)
    | inr k => exact le_max_right ..
  have h₁ := h.comp ht; rw [mul_one] at h₁; exact h₁
end
end Erdos366.Bands
