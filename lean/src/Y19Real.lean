import Y19Range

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

/-- A real extension of the truncated deficit. The extra variables
give each labelled occurrence its own multiple of the cutoff. -/
def realCost (d : Fin m → ℝ) (x : ℝ) :=
  signedCost τ q (padFlag ι F) (padRows P (fun i j => (a i j : E)))
    (joinVec d (fun _ : ι => x))

theorem realContinuous : Continuous (Function.uncurry (realCost τ q P a F)) := by
  have h := (signed_laws τ q (padFlag ι F) _
    (pad_independent τ P (fun i j => (a i j : E)))).2.2.2.1
  refine h.comp (show Continuous (fun z : (Fin m → ℝ) × ℝ =>
    joinVec z.1 (fun _ : ι => z.2)) from ?_)
  apply continuous_pi
  intro j
  unfold joinVec
  cases (Fintype.equivFin (Fin m ⊕ ι)).symm j with
  | inl k => exact (continuous_apply k).comp continuous_fst
  | inr k => exact continuous_snd

theorem realExact (u : Fin m → Tilt p) (z : Tilt p) (hu : ∀ j, u j ≠ 0) (hz : z ≠ 0) :
    realCost τ q P a F (fun j => nu p (u j)) (nu p z) =
      finiteCost τ q P (rowsOver p a) F u z := by
  have hin := pad_independent τ P (fun i j => (a i j : E))
  have hn (j : Fin (larger m ι)) : liftTaps ι u z j ≠ 0 := by
    unfold liftTaps joinVec
    cases (Fintype.equivFin (Fin m ⊕ ι)).symm j with
    | inl k => exact hu k
    | inr k => exact hz
  have he : joinVec (fun i => nu p (u i)) (fun _ : ι => nu p z) =
      fun j => nu p (liftTaps ι u z j) := by
    funext j
    unfold liftTaps joinVec
    cases (Fintype.equivFin (Fin m ⊕ ι)).symm j <;> rfl
  rw [realCost,he,(signed_laws τ q _ _ hin).1 _ hn,
      integral_volume τ q _ _ hn _ hin _ (pad_repr p P a)]
  unfold finiteCost factorQuot colength Layer.mass Coker
  rw [lift_range]

end
end Erdos366.Bands
