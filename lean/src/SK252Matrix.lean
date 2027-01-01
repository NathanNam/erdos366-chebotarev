import SK252Core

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


open PowerPrice Matrix
open scoped Matrix.Norms.L2Operator
variable {F X : Type} [Field F] {ι : Fin 2 → Type}
local notation "ν₀" => Var X ι

theorem blockSym252 (a : ι 0) (b : ι 1) (c : F) (τ : F →+* ℂ)
    (z : Option ν₀ → ℂ) (e : ν₀ → Bool) :
    (block252 a b c τ z e).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The two weighted off-diagonal entries receive the same sign product. -/
theorem matrix252 (a : ι 0) (b : ι 1) (c : F) (C : Fin 2 → ℝ) (τ : F →+* ℂ)
    (z : Option ν₀ → ℂ) (e : ν₀ → Bool) :
    two251 C (block252 a b c τ z e) =
      !![(0:ℂ), flip252 a b (center252 a b c C τ z) e;
          flip252 a b (center252 a b c C τ z) e, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [two251, block252, pairPoly252, twist252, lift209, sign226, flip252, center252, amp252]
  all_goals
    cases e (.inl ⟨0,a⟩) <;> cases e (.inl ⟨1,b⟩) <;> simp <;> ring

theorem norm252 (a : ι 0) (b : ι 1) (c : F) (C : Fin 2 → ℝ) (τ : F →+* ℂ)
    (z : Option ν₀ → ℂ) (e : ν₀ → Bool) :
    ‖two251 C (block252 a b c τ z e)‖ = ‖center252 a b c C τ z‖ := by
  rw [matrix252, pairNorm241]
  unfold flip252
  split_ifs <;> simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.blockSym252
#print axioms Erdos366.Skeleton.Neutral.matrix252
#print axioms Erdos366.Skeleton.Neutral.norm252
