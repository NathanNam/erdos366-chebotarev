import SK330Mod
import SK250End
import SK290End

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
variable {S X F μ A : Type} [Field F] {ι : S → Type}
  [Fintype S] [∀ s, Fintype (ι s)] [Finite X] [Nonempty X]
  (R : Rig F X ι) (path : Var X ι → Finset μ)
  [CommRing A] [Algebra ℚ A]
local notation "V" => MvPolynomial μ F
local notation "Y₀" => recode290 R.trial path

theorem coeff330 (x : X) (k : S → Fin (Nat.card X)) :
    (Y₀).gears.coeff x k = bind290 path (R.trial.gears.coeff x k) := by
  change (∏ s, bind290 path (R.trial.coeff s (k s) x)) =
    bind290 path (∏ s, R.trial.coeff s (k s) x)
  rw [map_prod]

/-- Arbitrary polynomial corrections to the signals and matrix
which are divisible by w give the required simultaneous anchor. -/
theorem gears330 (b : ℕ) (f : V →+* A) (w : A)
    (y : X → S → A) (Z : X → Matrix S S A)
    (hy : ∀ x i, w ∣ y x i - f (bind290 path (signal250 R x i)))
    (hz : ∀ x i j, w ∣ Z x i j) :
    ∃ P : X → (S → Fin (Nat.card X)) → A,
      (∀ x k, (∀ i, k i = 0) → P x k = 0) ∧
      ∀ x k, f (bind290 path (marks250 (X:=X) (F:=F) (ι:=ι) k)) *
        hermiteR b (y x) (Z x) (index250 (X:=X) k) =
        f ((Y₀).gears.coeff x k) + w * P x k := by
  have h (x : X) (k : S → Fin (Nat.card X)) :=
    split330 b w (f (bind290 path (marks250 (X:=X) (F:=F) (ι:=ι) k)))
      (fun i => f (bind290 path (signal250 R x i))) (y x) (Z x) (hy x) (hz x)
      (index250 (X:=X) k)
  choose P hzero he using h
  refine ⟨P,?_,?_⟩
  · intro x k hk
    apply hzero
    ext i
    change (k i).val = 0
    rw [hk]
    rfl
  · intro x k
    rw [he,coeff330,gear250]
    simp only [map_mul,map_prod,map_pow]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coeff330
#print axioms Erdos366.Skeleton.Neutral.gears330
