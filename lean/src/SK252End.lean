import SK252Phase
import SK252Descent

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
variable {K X J : Type} [Field K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) 1)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 10000000
variable {F : Type} [Field F] [Algebra ℚ F]

/-- At each torus point, the actual polynomial supplies a majorant
controlled by precisely the signed two-sensor average. -/
theorem paired252 {r : ℝ} (hr : 0 < r) [Fintype (P.Assign r)]
    [Fintype (ν[r] → Bool)]
    (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (a : P.Term 0) (b : P.Term 1) (c : F)
    (α : ℝ) (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) :
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    ‖center252 a b c C τ z‖ < 1 →
    ∃ g : (ν[r] → Bool) → P.Assign r → ℝ, (∀ e x, 0 ≤ g e x + 0) ∧
      (𝔼 e, 𝔼 x, g e x) ≤ (B:ℝ)/2 * (𝔼 x, 𝔼 e, score252 R C a b c τ z x e) +
        2*(1+Real.log (Nat.card (P.Assign r))) ∧
      ∀ e x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom τ (twist252 τ z e)
        (wire250 R B (pairPoly252 a b c) x k)‖^2) ≤ Real.exp (2*g e x) := by
  intro C hc
  obtain ⟨g,hg,hm,hg'⟩ := torus251 P hr R B hB (pairPoly252 a b c)
    α (sign226 F) root226 τ z s M hs hz (blockSym252 a b c τ z)
    (fun e => (norm252 a b c C τ z e).trans_lt hc)
  refine ⟨g,hg,?_,hg'⟩
  rw [expect_comm (f := fun x e => score252 R C a b c τ z x e)]
  have h : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  rw [h] at hm
  simp_rw [← phase252]
  exact hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paired252
