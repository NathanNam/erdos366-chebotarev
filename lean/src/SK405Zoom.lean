import SK289Quote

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

theorem transfer405 (hS : S.Valid) (T : ∀ n, Trial F (ν n) (X n)) (w : ∀ n, ν n → ℝ)
    (g h : Z.I → ℝ)
    (he : ∀ᶠ j in Z.U, S.coldPrice (T (Z.b j)) (w (Z.b j)) = g j)
    (hu : ∀ᶠ j in Z.U, (T (Z.b j)).price S.arena (S.lab (Z.cold v j)) (w (Z.b j)) ≤ h j) :
    mk Z.U g ≤ mk Z.U h := by
  have hf := mk_eq.mpr (Z.loss_cold hS v T w)
  exact (mk_congr he).symm.le.trans (hf.le.trans (mk_mono hu))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.transfer405
