import SK279Eval
import SK279Quad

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
variable [∀ i, Fintype (ι i)]

def score279 (R : Rig F X ι) (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (x : X) (k : I) (e : ν₁ → Bool) : ℝ :=
  signedQ241 (fun l => (.inl ⟨(0,k),l⟩ : ν₁)) (fun l => (.inl ⟨(1,k),l⟩ : ν₁))
    (a k) (b k) (vector279 R C τ z x (0,k)) (vector279 R C τ z x (1,k))
    (center279 a b c C τ z k) e

def value279 (R : Rig F X ι) (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (x : X) (k : I) : ℝ :=
  let v := vector279 R C τ z x
  let ξ := center279 a b c C τ z k
  ((∑ l, ‖v (0,k) l‖^2) + (∑ l, ‖v (1,k) l‖^2) -
    2 * (star ξ * v (0,k) (a k) * v (1,k) (b k)).re)/(1-‖ξ‖^2)

theorem phase279 [DecidableEq I] [Fintype I] (R : Rig F X ι)
    (C : Fin 2 × I → ℝ) (τ : F →+* ℂ)
    (z : Option ν₁ → ℂ) (x : X) (e : ν₁ → Bool) (hc : ∀ k, ‖center279 a b c C τ z k‖ < 1) :
    Erdos366.Change.Q (two251 C (eval279 a b c τ z e))
      (one251 C (fun i => R.signal τ (sig (twist279 τ z e ∘ some)) i x)) =
      ∑ k, score279 a b c R C τ z x k e := by
  rw [matrix279]
  have h := flipped279 a b _ e hc
  rw [quad279 _ h _ (norm279 _ h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [signal279,signal279]
  rfl

theorem mean279 [Fintype (ν₁ → Bool)] (R : Rig F X ι) (C : Fin 2 × I → ℝ)
    (τ : F →+* ℂ) (z : Option ν₁ → ℂ) (x : X) (k : I) (hc : ‖center279 a b c C τ z k‖ < 1) :
    (𝔼 e, score279 a b c R C τ z x k e) = value279 a b c R C τ z x k := by
  exact sample241 (fun l => (.inl ⟨(0,k),l⟩ : ν₁)) (fun l => (.inl ⟨(1,k),l⟩ : ν₁))
    (by intro i j h; simpa using h) (by intro i j h; simpa using h)
    (fun _ _ h => absurd (congrArg Prod.fst (congrArg Sigma.fst (Sum.inl.inj h)))
      (by decide : (0 : Fin 2) ≠ 1))
    (vector279 R C τ z x (0,k)) (vector279 R C τ z x (1,k)) (a k) (b k) _ hc

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.score279
#print axioms Erdos366.Skeleton.Neutral.value279
#print axioms Erdos366.Skeleton.Neutral.phase279
#print axioms Erdos366.Skeleton.Neutral.mean279
