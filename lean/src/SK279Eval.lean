import SK279Core
import SK279Block
import SK279Norm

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


open PowerPrice Finset
open scoped Matrix.Norms.L2Operator BigOperators
variable {F X I : Type} [Field F] {ι : Fin 2 × I → Type}
local notation "ν₁" => Var X ι
variable (a : ∀ k, ι (0,k)) (b : ∀ k, ι (1,k)) (c : I → F)

variable [DecidableEq I]

theorem evalSymm279 (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (e : ν₁ → Bool) :
    (eval279 a b c τ z e).IsSymm := by
  have h : (sheet279 (X := X) a b c).IsSymm := symm279 (edge279 a b c)
  exact Matrix.IsSymm.ext fun i j => by
    simp only [eval279,Matrix.smul_apply,Matrix.map_apply,h.apply j i]

theorem matrix279 (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (e : ν₁ → Bool) :
    two251 C (eval279 a b c τ z e) =
      Matrix.blockDiagonal (fun k =>
        let f := flip279 a b (center279 a b c C τ z) e k
        !![(0:ℂ),f;f,0]) := by
  let φ := MvPolynomial.eval₂Hom τ (twist279 τ z e ∘ some)
  have eq : vertex279 C (edge279 a b c) φ (z none) =
      flip279 a b (center279 a b c C τ z) e := by
    funext k
    simp [vertex279,edge279,φ,twist279,lift209,sign226,flip279,center279,amp279]
    cases e (.inl ⟨(0,k),a k⟩) <;> cases e (.inl ⟨(1,k),b k⟩) <;> simp <;> ring
  exact (block279 C (edge279 a b c) φ (z none)).trans (by rw [eq])

omit [DecidableEq I] in
theorem flipped279 (w : I → ℂ) (e : ν₁ → Bool) (h : ∀ k, ‖w k‖ < 1) :
    ∀ k, ‖flip279 a b w e k‖ < 1 := by
  intro k
  unfold flip279
  split_ifs <;> simpa using h k

theorem normEval279 [Fintype I] (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (e : ν₁ → Bool) (hc : ∀ k, ‖center279 a b c C τ z k‖ < 1) :
    ‖two251 C (eval279 a b c τ z e)‖ < 1 := by
  rw [matrix279]
  exact norm279 _ (flipped279 a b _ e hc)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.evalSymm279
#print axioms Erdos366.Skeleton.Neutral.matrix279
#print axioms Erdos366.Skeleton.Neutral.flipped279
#print axioms Erdos366.Skeleton.Neutral.normEval279
