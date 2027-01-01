import SK567End
import SK568End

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


open PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D D' : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : D' ≃ D) (b : ℝ)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "ν₁" => Var (Mux.Assign L₀ b) (Mux.Term L₀)

variable [Fintype D] [Fintype D'] [Fintype X] [Fintype J] [Nonempty X]
    {F B : Type} [Field F] [CharZero F] [IsAlgClosed F] [Field B]
    (ι : K →+* F) (H : ℝ) (σ : F →+* B)
local notation "Y₀" => P.rig ι 1 H true b
local notation "Y₁" => Mux.rig L₀ ι 1 H true b
local notation "R₀" => recode290 (Rig.trial Y₀) (route290 P b)
local notation "R₁" => recode290 (Rig.trial Y₁) (route290 L₀ b)
local notation "p₀" => rename565 P e b
local notation "a₀" => assign565 P e b
local notation "k₀" => idx565 P e b

local notation "U₀" => noise298 P b
local notation "U₁" => noise298 L₀ b
local notation "Q₁" => Mux.Assign L₀ b → (D' → Fin (Nat.card (Mux.Assign L₀ b))) → aux342 L₀ b F

theorem original569 (Q : Q₁) (z : Option ν₀ → B) (x : P.Assign b)
    (k : D → Fin (Nat.card (P.Assign b))) :
    original300 R₀ U₀ (move567 P e b Q) σ z x k =
    original300 R₁ U₁ Q σ (z ∘ Option.map p₀) (a₀ x) (k₀ k) := by
  unfold original300
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) rfl ?_)
  · exact (gears568 P e b ι H σ (z ∘ some) x k).symm
  · exact eval567 P e b σ z (Q (a₀ x) (k₀ k))

theorem norm569 (Q : Q₁) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (x : P.Assign b) :
    (∑ᶠ k, ‖original300 R₀ U₀ (move567 P e b Q) τ z x k‖^2) =
    ∑ᶠ k, ‖original300 R₁ U₁ Q τ (z ∘ Option.map p₀) (a₀ x) k‖^2 :=
  squared565 P e b _ _ (original569 P e b ι H τ Q z x)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.original569
#print axioms Erdos366.Skeleton.Neutral.norm569
