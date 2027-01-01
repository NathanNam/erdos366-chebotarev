import SK279Phase
import SK252End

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
variable {K X J I : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [DecidableEq I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
variable {F : Type} [Field F] [Algebra ℚ F]

/-- At each torus point, the actual polynomial supplies a majorant
controlled by precisely the sum of pair averages on one assignment space. -/
theorem joint279 {r : ℝ} (hr : 0 < r) [Fintype (P.Assign r)]
    [Fintype (ν[r] → Bool)]
    (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (a : ∀ k, P.Term (0,k)) (b : ∀ k, P.Term (1,k)) (c : I → F)
    (α : ℝ) (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) :
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    (∀ k, ‖center279 a b c C τ z k‖ < 1) →
    ∃ g : (ν[r] → Bool) → P.Assign r → ℝ, (∀ e x, 0 ≤ g e x + 0) ∧
      (𝔼 e, 𝔼 x, g e x) ≤ (B:ℝ)/2 * (𝔼 x, ∑ k, value279 a b c R C τ z x k) +
        (Fintype.card (Fin 2 × I):ℝ)*(1+Real.log (Nat.card (P.Assign r))) ∧
      ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom τ (twist279 τ z e)
        (wire250 R B (sheet279 a b c) x k)‖^2) ≤ Real.exp (2*g e x) := by
  intro C hc
  obtain ⟨g,hg,hm,hg'⟩ := torus251 P hr R B hB (sheet279 a b c)
    α (sign226 F) root226 τ z s M hs hz (evalSymm279 a b c τ z)
    (fun e => normEval279 a b c C τ z e hc)
  refine ⟨g,hg,?_,hg'⟩
  have hv (x : P.Assign r) : (𝔼 e, ∑ k, score279 a b c R C τ z x k e) =
      ∑ k, value279 a b c R C τ z x k := by
    rw [expect_sum_comm]
    exact Finset.sum_congr rfl fun k _ => mean279 a b c R C τ z x k (hc k)
  simp_rw [← hv]
  rw [expect_comm (f := fun x e => ∑ k, score279 a b c R C τ z x k e)]
  simp_rw [← phase279 a b c R C τ z _ _ hc]
  exact hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint279
