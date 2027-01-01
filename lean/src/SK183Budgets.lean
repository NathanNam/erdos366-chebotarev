import SK183BoxRun
import SK183MinHeight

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (Basis)

omit [IsGalois ℚ E] in
/-- The bounded-gap result for actual weighted boxes given the two
finite-place budgets, volume and scalar carry. -/

theorem budgetRun183 {I : Type} [Fintype I] (f : I → Row E →ₗ[E] E) (A : Set (FinPlace E)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (ρ Δ ε : ℝ), 1 < ρ → 0 < ε →
    ∀ (F : ℕ → FinPlace E → Box E)
      (L : ℝ),
    let R := fun j : ℕ => ρ^j * (-Δ + ε)
    let T := fun j : ℕ => ρ^j * (-Δ - ε/2)
    (∀ᶠ j : ℕ in atTop,
      (∀ᶠ v in cofinite, F j v = Box.std) ∧ (∀ v, (F j v).UnitDet v) ∧
      (∀ v ∉ A, (F j v).Exact v) ∧
      ∃ (r : Place E → ℝ) (m : ℝ), HasMean r m ∧
        (∀ v, r (.fin v) ≤ (F j v).vol) ∧ (∀ v, r (.inf v) ≤ 0) ∧
        2*C + 2*ρ^j*Δ - ρ^j*ε/2 ≤ m) →
    (∀ᶠ j : ℕ in atTop, bad183 (F j) (R j) (T j) →
      ∀ x ∈ rowBall183 (F j) (T j), x ≠ 0 →
        lineBudget183 f x (L * ρ^j - T j) (ρ^j * (Δ + ε/8))) →
    (∀ᶠ j : ℕ in atTop, ∃ c : E, c ≠ 0 ∧ ∀ x ∈ rowBall183 (F j) (T j),
       c • x ∈ rowBall183 (F (j+1)) (R (j+1))) →
    ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
      ∃ b : Basis (Fin 2) E (Row E), ∀ i, b i ∈ rowBall183 (F t) (R t) := by

  obtain ⟨C,hC⟩ := boxRun183 A hA
  obtain ⟨D,_,hD⟩ := lineBounds183 f
  refine ⟨C,?_⟩
  intro ρ Δ ε hρ hε F L R T hvol hh hcarry
  refine hC ρ Δ ε hρ hε F (fun U => Fintype.card I * (lineHeight183 U + D))
    (Fintype.card I * (L+D)) hvol ?_ hcarry
  filter_upwards [hh] with j hj
  intro hbad
  apply hD _ _ _ _ _ _ (one_le_pow₀ hρ.le) hε hbad
  intro x hx hne
  rw [show -T j - ρ^j * (3*ε/8) = ρ^j * (Δ + ε/8) by dsimp [T]; ring]
  exact hj hbad x hx hne

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.budgetRun183
