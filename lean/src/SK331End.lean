import SK331Gate
import SK255Eval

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


open Gauss PowerPrice Erdos366.Hermite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S X F μ B : Type} [Field F] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ) (U : Finset μ)
  [Field B]
local notation "U₊" => unitSet302 U
local notation "V₊" => MvPolynomial (Option μ ⊕ ↥U₊) F
local notation "Y₀" => recode290 R.trial path

variable [Algebra ℚ F]

/-- Simultaneously in the target field, point, assignment and multi-index. -/
theorem exact331 (b : ℕ) (y : X → S → V₊) (Z : X → Matrix S S V₊)
    (hy : ∀ x i, diff331 U ∣ y x i - ins331 U (bind290 path (signal250 R x i)))
    (hz : ∀ x i j, diff331 U ∣ Z x i j) :
    ∃ P : X → (S → Fin (Nat.card X)) → V₊,
      (∀ x k, (∀ i, k i = 0) → P x k = 0) ∧
      ∀ (B : Type) [Field B] [Algebra ℚ B] (σ : F →+* B) (z : Option μ → B) x k,
        original300 Y₀ U P σ z x k =
          (∏ s : S, PowerPrice.mark (send290 path (z ∘ some)) s (k s)) *
          hermiteR b (ev331 U σ z ∘ y x) ((Z x).map (ev331 U σ z)) (index250 (X:=X) k) := by
  obtain ⟨P,h₀,h⟩ := evaluate331 R path U b y Z hy hz
  refine ⟨P,h₀,?_⟩
  intro B _ _ σ z x k
  exact (h B σ z x k).trans (congrArg₂ (· * ·)
    (markMap255 (X:=X) (ι:=ι) σ (send290 path (z ∘ some)) k)
    (hermiteR_map (ev331 U σ z) b (y x) (Z x) (index250 (X:=X) k)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact331
