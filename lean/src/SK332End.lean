import SK332Map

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


open Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D : Type} [Field K] [NumberField K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 8500000

theorem field332 (T b : ℝ) (Z : Finset Ω) :
    ∃ F : IntermediateField K Ω, FiniteDimensional K F ∧ (∀ z ∈ Z, z ∈ F) ∧
      ∃ R : Rig F (P.Assign b) P.Term,
        mapped332 R F.val.toRingHom = P.rig ι₀ 1 T true b ∧
        ∀ n : ℕ, 0 < n →
          extend197 F.val.toRingHom (protect332 R (route290 P b) (noise298 P b) n) =
            trial298 P T b (some n) := by
  let W := P.rig ι₀ 1 T true b
  obtain ⟨F,hF,hZ,B,hc,_⟩ := rigField250 W Z
  let R : Rig F (P.Assign b) P.Term :=
    ⟨W.env,W.tap,W.top,B.coeff,W.tap_zero,B.integral⟩
  have he : mapped332 R F.val.toRingHom = W := by
    apply Rig.ext
    · rfl
    · rfl
    · rfl
    · exact funext fun s => funext fun i => funext fun x => hc s i x
  refine ⟨F,hF,hZ,R,he,fun n hn => ?_⟩
  rw [protect_map332,he,trial298]
  split
  · omega
  · rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.field332
