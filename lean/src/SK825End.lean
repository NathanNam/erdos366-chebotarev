import SK822End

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


open Finset Real Erdos366.Register
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def priced825 (R y H Z A V : ℝ) := A + R/2 * log (y^2 + jointConstant*H*y) +
    R * (1 + V - y^2)/(2*Z^2)

theorem price825 {h : ℕ} (s : Spacing.Data h) (y H Z V : ℝ) :
    rate822 s y H Z V = priced825 s.r y H Z (interaction802 s) V := rfl

theorem mean825 {I : Type} [Fintype I] [Nonempty I] (R y H Z : ℝ) (A V : I → ℝ) :
    (𝔼 i, priced825 R y H Z (A i) (V i)) = priced825 R y H Z (𝔼 i, A i) (𝔼 i, V i) := by
  unfold priced825
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    ← expect_div,← mul_expect,expect_sub_distrib,expect_add_distrib,
    Fintype.expect_const,Fintype.expect_const]

theorem average825 {I : Type} [Fintype I] [Nonempty I] {R y H Z : ℝ} (A V : I → ℝ)
    (hr : 0 ≤ R) (hv : 1 + (𝔼 i, V i) ≤ y^2) :
    (𝔼 i, priced825 R y H Z (A i) (V i)) ≤
      (𝔼 i, A i) + R/2 * log (y^2 + jointConstant*H*y) := by
  rw [mean825,priced825]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hv)) (by positivity))

theorem mass825 {D : Type} [Fintype D] {k : ℕ} (s : Spacing.Data k) (σ : D ≃ Fin k)
    (p q : D → ℝ) (hp : ∀ i, s.p (σ i) = p i) (hq : ∀ i, s.q (σ i) = q i) :
    s.r = ∑ i, (p i - q i) := by
  rw [Spacing.Data.r,← σ.sum_comp s.m]
  refine sum_congr rfl fun i _ => ?_
  rw [← (ends806 s (σ i)).2.2,hp,hq]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priced825
#print axioms Erdos366.Skeleton.Neutral.price825
#print axioms Erdos366.Skeleton.Neutral.mean825
#print axioms Erdos366.Skeleton.Neutral.average825
#print axioms Erdos366.Skeleton.Neutral.mass825
