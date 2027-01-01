import SK251Point
import SK251Rate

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


open PowerPrice Erdos366.Hermite
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype D]
  (P : WindowPrice.Mux K A J D N)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 7200000
open scoped Matrix.Norms.L2Operator BigOperators
variable {F : Type} [Field F] [Algebra ℚ F]
open Finset

/-- Uniform majorants of the exact form requested in the torus
clause of deformation210. Only the phase average of Q enters the charge. -/
theorem torus251 {r : ℝ} (hr : 0 < r) [Fintype (P.Assign r)]
    (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (Z : Matrix D D (MvPolynomial ν[r] F))
    (α : ℝ) {Λ : Type} [Fintype Λ] [Nonempty Λ] (χ : Λ → ν[r] → F)
    (hχ : ∀ j, phases209 (χ j))
    (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l))) :
    let u := fun j o => τ (lift209 (χ j) o) * z o
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    let y := fun j x i => R.signal τ (sig (u j ∘ some)) i x
    let W := fun j => (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (u j ∘ some))
    let q := fun j x => Erdos366.Change.Q (two251 C (W j)) (one251 C (y j x))
    (∀ j, (W j).IsSymm) → (∀ j, ‖two251 C (W j)‖ < 1) →
    ∃ g : Λ → P.Assign r → ℝ, (∀ j x, 0 ≤ g j x + 0) ∧
      (𝔼 j, 𝔼 x, g j x) ≤ (B:ℝ)/2 * (𝔼 j, 𝔼 x, q j x) +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign r))) ∧
      ∀ j x, (∑ᶠ k, ‖MvPolynomial.eval₂Hom τ (u j) (wire250 R B Z x k)‖^2) ≤
        Real.exp (2*g j x) := by
  intro u C y W q hW hn
  have hh := fun j x => actual251 P hr R B hB Z α (χ j) (hχ j) τ z s M hs hz x (hW j) (hn j)
  let L := (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign r)))
  refine ⟨fun j x => (B:ℝ) * q j x / 2 + L,?_,?_,fun j x => (hh j x).2⟩
  · intro j x
    rw [add_zero]
    exact (hh j x).1
  · have e : ∀ j x, (B:ℝ) * q j x / 2 = (B:ℝ)/2 * q j x := by intros;ring
    simp_rw [e,expect_add_distrib,Fintype.expect_const,← mul_expect]
    exact le_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.torus251
