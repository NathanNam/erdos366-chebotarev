import SK252Matrix
import SK252Vector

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


open PowerPrice
open scoped Matrix.Norms.L2Operator
variable {F X : Type} [Field F] {ι : Fin 2 → Type}
local notation "ν₀" => Var X ι
open Finset
open scoped BigOperators
variable [∀ i, Fintype (ι i)]

def score252 (R : Rig F X ι) (C : Fin 2 → ℝ) (a : ι 0) (b : ι 1)
    (c : F) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (x : X) (e : ν₀ → Bool) : ℝ :=
  signedQ241 (fun k => (.inl ⟨0,k⟩ : ν₀)) (fun k => (.inl ⟨1,k⟩ : ν₀)) a b
    (vector252 R C τ z x 0) (vector252 R C τ z x 1) (center252 a b c C τ z) e

theorem phase252 (R : Rig F X ι) (C : Fin 2 → ℝ) (a : ι 0) (b : ι 1)
    (c : F) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (x : X) (e : ν₀ → Bool) :
    Erdos366.Change.Q (two251 C (block252 a b c τ z e))
      (one251 C (fun i => R.signal τ (sig (twist252 τ z e ∘ some)) i x)) =
      score252 R C a b c τ z x e := by
  rw [matrix252,signal252]
  rfl

theorem phaseMean252 [Fintype (ν₀ → Bool)]
    (R : Rig F X ι) (C : Fin 2 → ℝ) (a : ι 0) (b : ι 1)
    (c : F) (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (x : X)
    (hc : ‖center252 a b c C τ z‖ < 1) :
    let v := vector252 R C τ z x
    let ξ := center252 a b c C τ z
    (𝔼 e, score252 R C a b c τ z x e) =
      ((∑ k, ‖v 0 k‖^2) + (∑ k, ‖v 1 k‖^2) - 2 * (star ξ * v 0 a * v 1 b).re)/(1-‖ξ‖^2) := by
  intro v ξ
  exact sample241 (fun k => (.inl ⟨0,k⟩ : ν₀)) (fun k => (.inl ⟨1,k⟩ : ν₀))
    (by intro k l h; simpa using h) (by intro k l h; simpa using h)
    (fun _ _ h => absurd (congrArg Sigma.fst (Sum.inl.inj h)) (by decide : (0 : Fin 2) ≠ 1))
    (v 0) (v 1) a b ξ hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.score252
#print axioms Erdos366.Skeleton.Neutral.phase252
#print axioms Erdos366.Skeleton.Neutral.phaseMean252
