import SK521End
import SK418End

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


open PowerPrice Finset WindowPrice Gauss Erdos366.Prices.Cut Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (k : I) (b : ℝ)
variable [Fintype I] [Fintype X] [Fintype J]
local notation "ν₀" => Var (P.Assign b) P.Term
local notation "S₀" => sub521 P k
local notation "ν₁" => Var (Mux.Assign S₀ b) (Mux.Term S₀)
set_option maxHeartbeats 9500000

def slot522 : ν₁ → ν₀
  | .inl ⟨i,t⟩ => .inl ⟨(i,k),t⟩
  | .inr (i,j) => .inr ((i,k),j.castLE (card521 P k b))

theorem sensor522 (H α ε : ℝ) (l : ν₁) :
    sensorW210 S₀ H b α ε l = sensorW210 P H b α ε (slot522 P k b l) ∧
    sensorF210 S₀ b α l = sensorF210 P b α (slot522 P k b l) := by
  rcases l with ⟨i,t⟩|⟨i,j⟩ <;> exact ⟨rfl,rfl⟩

theorem levels522 (H α ε : ℝ) (l : ν₁) :
    modeW291 S₀ b true (sensorW210 S₀ H b α ε) l =
      modeW291 P b true (sensorW210 P H b α ε) (slot522 P k b l) := by
  rcases l with ⟨i,j,_|a⟩|⟨i,j⟩
  · cases j using Fin.cases <;> rfl
  · rfl
  · rfl

variable (C : Fin 2 × I → ℝ) (R : Fin 2 × I → Fin (N+1) → ℝ) (T : Fin N → ℝ)

theorem shift522 (l : ν₁) :
    shift384 S₀ b (fun i => C (i,k)) (fun i => R (i,k)) T l =
      shift384 P b C R T (slot522 P k b l) := by
  rcases l with ⟨i,j,_|a⟩|⟨i,j⟩ <;> rfl

theorem shell522 (α M : ℝ) (z : Option ν₀ → ℂ)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l =>
      shift384 P b C R T l - b*sensorF210 P b α l))) :
    shell455 S₀ b (z ∘ Option.map (slot522 P k b)) α M (fun i => C (i,k)) (fun i => R (i,k)) T := by
  rintro (_|l)
  · exact hz none
  · change ‖z (some (slot522 P k b l))‖ = Real.exp
      (shift384 S₀ b (fun i => C (i,k)) (fun i => R (i,k)) T l - b*sensorF210 S₀ b α l)
    rw [shift522,(sensor522 P k b 0 α 0 l).2]
    exact hz (some (slot522 P k b l))

def grid522 (κ M H α ε : ℝ) : Option ν₀ → ℝ :=
  pad (modeW291 P b true (sensorW210 P H b α ε)) +
    fun o : Option ν₀ => (κ/b) * o.elim (-M) (shift384 P b C R T)

theorem restrict522 (κ M H α ε : ℝ) (o : Option ν₁) :
    grid418 S₀ κ M (fun i => C (i,k)) (fun i => R (i,k)) T H b α ε o =
    grid522 P b C R T κ M H α ε (Option.map (slot522 P k b) o) := by
  cases o with
  | none => rfl
  | some l =>
    change modeW291 S₀ b true (sensorW210 S₀ H b α ε) l +
      κ/b * shift384 S₀ b (fun i => C (i,k)) (fun i => R (i,k)) T l =
      modeW291 P b true (sensorW210 P H b α ε) (slot522 P k b l) +
      κ/b * shift384 P b C R T (slot522 P k b l)
    rw [levels522,shift522]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot522
#print axioms Erdos366.Skeleton.Neutral.sensor522
#print axioms Erdos366.Skeleton.Neutral.levels522
#print axioms Erdos366.Skeleton.Neutral.shift522
#print axioms Erdos366.Skeleton.Neutral.shell522
#print axioms Erdos366.Skeleton.Neutral.grid522
#print axioms Erdos366.Skeleton.Neutral.restrict522
