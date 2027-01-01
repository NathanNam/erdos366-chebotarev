import SK250RigField
import SK250Wire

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
variable [NumberField K]
local notation "Ω" => AlgebraicClosure K

/-- At every real scale and with optional extra coefficients we can
choose a single sensor field admitting every polynomial twist. -/
theorem field250 (T r : ℝ) (U : Finset Ω) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ (∀ z ∈ U, z ∈ F) ∧
    ∃ R : Rig F (P.Assign r) P.Term,
      (∀ s t x, F.val.toRingHom (R.coeff s t x) =
        (P.rig (algebraMap K Ω) 1 T true r).coeff s t x) ∧
      extend197 F.val.toRingHom R.trial = (P.rig (algebraMap K Ω) 1 T true r).trial ∧
      ∀ (B : ℕ) (Z : Matrix D D (MvPolynomial ν[r] F)) (x : P.Assign r),
        Erdos366.Prices.Cut.atOne (wire250 R B Z x) = R.trial.gears.coeff x := by
  obtain ⟨F,hF,hU,R,hc,he⟩ := rigField250 (P.rig (algebraMap K Ω) 1 T true r) U
  exact ⟨F,hF,hU,R,hc,he,wireOne250 R⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.field250
