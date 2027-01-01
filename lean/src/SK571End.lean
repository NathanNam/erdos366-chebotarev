import SK566End
import SK522End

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


open Erdos366.Prices.Cut PowerPrice WindowPrice Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J D I : Type} [Field K] {A : Env X} {N : ℕ}
    (P : Mux K A J D N) (e : (Fin 2 × I) ≃ D) (b : ℝ)
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000
local notation "L₀" => shuffle565 P e
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "ν₁" => Var (Mux.Assign L₀ b) (Mux.Term L₀)


local notation "p₀" => rename565 P e b
variable (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)

def shift571 : ν₀ → ℝ := shift384 L₀ b C R T ∘ (p₀).symm

def grid571 (κ M H α ε : ℝ) : Option ν₀ → ℝ :=
  pad (modeW291 P b true (sensorW210 P H b α ε)) +
    fun o : Option ν₀ => (κ/b) * o.elim (-M) (shift571 P e b C R T)

theorem shiftMap571 (l : ν₁) :
    shift571 P e b C R T (p₀ l) = shift384 L₀ b C R T l := by
  simp only [shift571, Function.comp_apply, Equiv.symm_apply_apply]

theorem gridMap571 (κ M H α ε : ℝ) (o : Option ν₁) :
    grid522 L₀ b C R T κ M H α ε o =
      grid571 P e b C R T κ M H α ε (Option.map p₀ o) := by
  cases o with
  | none => rfl
  | some l =>
    change modeW291 L₀ b true (sensorW210 L₀ H b α ε) l +
        κ/b * shift384 L₀ b C R T l =
      modeW291 P b true (sensorW210 P H b α ε) (p₀ l) +
        κ/b * shift571 P e b C R T (p₀ l)
    rw [levels566,shiftMap571]

theorem shell571 (α M : ℝ) (z : Option ν₀ → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift571 P e b C R T l - b*sensorF210 P b α l))) :
    ∀ o : Option ν₁, ‖z (Option.map p₀ o)‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 L₀ b C R T l - b*sensorF210 L₀ b α l)) := by
  rintro (_|l)
  · exact hz none
  · have h := hz (some (p₀ l))
    change ‖z (some (p₀ l))‖ = Real.exp
      (shift571 P e b C R T (p₀ l) - b*sensorF210 P b α (p₀ l)) at h
    rw [shiftMap571,← (sensor566 P e b 0 α 0 l).2] at h
    exact h

theorem noise571 [Fintype I] [Fintype D] (l : ν₀) (h : l ∈ noise298 P b) :
    shift571 P e b C R T l = 0 := by
  obtain ⟨j,rfl⟩ := (p₀).surjective l
  rw [shiftMap571]
  exact noise384 L₀ b C R T j ((noise566 P e b j).mp h)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shift571
#print axioms Erdos366.Skeleton.Neutral.grid571
#print axioms Erdos366.Skeleton.Neutral.shiftMap571
#print axioms Erdos366.Skeleton.Neutral.gridMap571
#print axioms Erdos366.Skeleton.Neutral.shell571
#print axioms Erdos366.Skeleton.Neutral.noise571
