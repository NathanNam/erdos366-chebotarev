import SK405Zoom
import SK404End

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


open Gauss Asymptotic
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {ι : K →+* F} {S : Gauss.System ι} (Z : Gauss.Zoom S) (v : FinPlace K)
    {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
set_option maxHeartbeats 9100000

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] {μ : ℕ → Type}
    {I : Type} [Fintype I] (Y : ∀ n, Trial F (μ n) (X n)) (s : ℕ → I → Plane)
    (U : ∀ n, Finset (ν n)) (r : ∀ n, I → X n → MvPolynomial (ν n ⊕ ↥(U n)) F)
    (w : ∀ n, ν n → ℝ)

theorem powers405 (hS : S.Valid)
    (hw : ∀ᶠ j in Z.U, ∀ i ∈ U (Z.b j), w (Z.b j) i = 0)
    (hc : ∀ᶠ j in Z.U, ∀ i x,
      S.cold.av (y404 (U (Z.b j)) (r (Z.b j)) S.arena (w (Z.b j)) i x) ≤ 1)
    (hs : ∀ᶠ j in Z.U, ∀ i x,
      (S.lab (Z.cold v j)).av (y404 (U (Z.b j)) (r (Z.b j)) S.arena (w (Z.b j)) i x) ≤ 1) :
    mk Z.U (fun j => amount404 (Y (Z.b j)) (s (Z.b j)) (U (Z.b j)) (r (Z.b j))
      S.arena (w (Z.b j)) S.cold) ≤
    mk Z.U (fun j => amount404 (Y (Z.b j)) (s (Z.b j)) (U (Z.b j)) (r (Z.b j))
      S.arena (w (Z.b j)) (S.lab (Z.cold v j))) := by
  choose T ht using fun n => transport404 (Y n) (s n) (U n) (r n) S
  apply transfer405 Z v hS T w
  · filter_upwards [hw,hc] with j hj hk
    exact (ht (Z.b j) _ hj).1 hk
  · filter_upwards [hw,hs] with j hj hk
    exact (ht (Z.b j) _ hj).2 _ (S.generic_lab (Z.cold v j)) hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.powers405
