import SK416Integral
import SK255Scalars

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


open Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {F B μ : Type} [Field F] [Field B] (U : Finset μ)
set_option maxHeartbeats 6400000

variable {K : Type} [Field K] [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)

theorem family416 (a : F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in Z.U, ∀ (μ : Type) (U : Finset μ) (z : Option μ → S.B),
      (∀ i ∈ U, (S.lab (Z.cold v j)).av (z (some i)) = 1) →
      ∀ p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F, cleared416 U a p →
        (S.lab (Z.cold v j)).av (ev331 U S.arena.emb z p) < Real.exp (δ / (Z.b j : ℝ)) := by
  filter_upwards [scalar406 Z v a hδ] with j hj
  intro μ U z hz p hp
  exact (control416 U _ (S.lab (Z.cold v j)).ultra S.arena.emb z hz hp).trans_lt hj

omit [Algebra.IsAlgebraic ℚ F] [CharZero F] in
theorem cold416 {a : F} (z : Option μ → S.B) (hz : ∀ i ∈ U, S.cold.av (z (some i)) = 1)
    {p : MvPolynomial (Option μ ⊕ ↥(unitSet302 U)) F} (h : cleared416 U a p) :
    S.cold.av (ev331 U S.arena.emb z p) ≤ 1 :=
  (control416 U _ S.cold.ultra S.arena.emb z hz h).trans (scalar255 S a)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family416
#print axioms Erdos366.Skeleton.Neutral.cold416
