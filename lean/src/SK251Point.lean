import SK251Box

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

theorem qNonneg251 {I : Type} [Fintype I] (W : Matrix I I ℂ) (y : I → ℂ)
    (hs : W.IsSymm) (hn : ‖W‖ < 1) : 0 ≤ Erdos366.Change.Q W y := by
  have h := gaussian_bound y 0 W hs hn 1
  simp [Real.one_le_exp_iff] at h
  linarith only [h]

/-- A torus point, one phase, one assignment, and the entire tensor. -/
theorem actual251 {r : ℝ} (hr : 0 < r) (R : Rig F (P.Assign r) P.Term)
    (B : ℕ) (hB : 0 < B) (Z : Matrix D D (MvPolynomial ν[r] F))
    (α : ℝ) (χ : ν[r] → F) (hχ : phases209 χ)
    (τ : F →+* ℂ) (z : Option ν[r] → ℂ) (s : ν[r] → ℝ) (M : ℝ)
    (hs : ∀ i k, s (.inr (i,k)) = 0)
    (hz : ∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun l => s l - r*sensorF210 P r α l)))
    (x : P.Assign r) :
    let u := fun o => τ (lift209 χ o) * z o
    let C := fun i => -(Real.log (r*(P.weight i * Real.exp (-2*α))/B))/2
    let y := fun i => R.signal τ (sig (u ∘ some)) i x
    let W := (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (u ∘ some))
    let g := (B:ℝ)*Erdos366.Change.Q (two251 C W) (one251 C y)/2 +
        (Fintype.card D : ℝ)*(1+Real.log (Nat.card (P.Assign r)))
    W.IsSymm → ‖two251 C W‖ < 1 →
    0 ≤ g ∧ (∑ᶠ k : R.trial.gears.idx, ‖MvPolynomial.eval₂Hom τ u
      (wire250 R B Z x k)‖^2) ≤ Real.exp (2*g) := by
  intro u C y W g hW hn
  constructor
  · have hq := qNonneg251 _ (one251 C y) (symm251 C W hW) hn
    have hl := Real.log_natCast_nonneg (Nat.card (P.Assign r))
    unfold g
    positivity
  · exact (tensor250 P hr R B hB Z α χ hχ τ z s M hs hz x).trans_le
      (box251 C B y W (P.Assign r) hB hW hn)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.qNonneg251
#print axioms Erdos366.Skeleton.Neutral.actual251
