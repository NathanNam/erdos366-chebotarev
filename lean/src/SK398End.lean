import SK398Live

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


open Erdos366.Prices.Cut
open Gauss PowerPrice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K X J I F B : Type} [Field K] [Field B] [Field F] {A : Env X} {N : ℕ}
    (P : WindowPrice.Mux K A J I N)
local notation "ν[" b "]" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5500000

variable [Fintype I]


theorem noise398 (H b α ε κ M : ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ) :
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
    ∀ (v : AbsoluteValue B ℝ) (z : Option ν[b] → B),
      (∀ o, v (z o) = Real.exp (-ρ o)) →
      ∀ l ∈ noise298 P b, v (z (some l)) = 1 := by
  intro w ρ v z hz l hl
  rw [hz]
  change Real.exp (-(modeW291 P b true (sensorW210 P H b α ε) l +
    κ/b * shift384 P b C R T l)) = 1
  rw [quiet298 P H b α ε l hl,noise384 P b C R T l hl,mul_zero,zero_add,neg_zero,Real.exp_zero]

theorem local398 (H b α ε κ M : ℝ) (C : I → ℝ) (R : I → Fin (N+1) → ℝ) (T : Fin N → ℝ)
    (Y : Rig F (P.Assign b) P.Term) :
    let w := modeW291 P b true (sensorW210 P H b α ε)
    let ρ := pad w + (fun o : Option ν[b] => (κ/b) * o.elim (-M) (shift384 P b C R T))
    ∀ (v : AbsoluteValue B ℝ), IsNonarchimedean v →
      ∀ (σ : F →+* B) (z : Option ν[b] → B), (∀ a, v (σ a) ≤ 1) →
      (∀ o, v (z o) = Real.exp (-ρ o)) → ∀ x i j,
        v (ev331 (noise298 P b) σ z
          (local333 P b Y (ins331 (noise298 P b)) x i j)) ≤ 1 := by
  intro w ρ v hv σ z hσ hz
  exact live398 P b Y v hv σ z hσ (noise398 P H b α ε κ M C R T v z hz)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise398
#print axioms Erdos366.Skeleton.Neutral.local398
