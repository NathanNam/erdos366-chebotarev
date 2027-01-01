import SK250Field
import SK250Energy

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open PowerPrice Erdos366.Hermite
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 7200000
variable {F : Type} [Field F] [Algebra ℚ F]

/-- The full square sum in deformation210, with the original set of
gear indices, reduced to an ordinary sum of Hermite coefficients.
The auxiliary complex coordinate is not acted on by the phases. -/
theorem tensor250 {r : ℝ} (hr : 0 < r) (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (Z : Matrix D D (MvPolynomial ν[r] F))
    (α : ℝ) (χ : ν[r] → F) (hχ : phases209 χ)
    (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l)))
    (x : P.Assign r) :
    let u := fun o => τ (lift209 χ o) * z o
    let m := fun i => P.weight i * Real.exp (-2*α)
    let y := fun i => R.signal τ (sig (u ∘ some)) i x
    let W := (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (u ∘ some))
    (∑ᶠ k : R.trial.gears.idx, ‖MvPolynomial.eval₂Hom τ u (wire250 R B Z x k)‖^2) =
      ∑ k : D → Fin (Nat.card (P.Assign r)),
        (Real.exp (-(B:ℝ) * ∑ i, penalty (-(Real.log (r*m i/B))/2) ((k i).val / (B:ℝ))) *
          ‖hermite B y W (index250 (X := P.Assign r) k)‖)^2 := by
  intro u m y W
  change (∑ᶠ k : D → Fin (Nat.card (P.Assign r)),
    ‖MvPolynomial.eval₂Hom τ u (wire250 R B Z x k)‖^2) = _
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (fun t : ℝ => t^2) (norm250 P hr R B hB Z α χ hχ τ z s M hs hz x k)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tensor250
