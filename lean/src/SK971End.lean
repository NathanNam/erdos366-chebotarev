import SK949End
import SK943End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (c : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) (base : Read L.series A)
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000


theorem taps971 [WindowLaws L] (y : D → ∀ j, X j → L.R j)
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (p : D → ℝ → ℝ) (t : D → ℝ)
    (hp : ∀ i, Radial 0 (p i)) (ht : ∀ i, 0 ≤ t i)
    (hle : ∀ i r, 0 < r → p i r ≤ t i)
    (h : ∀ i, Read.tap (up (t i)) (y i) ≤ base) :
    demand944 c A y p ≤ base := by
  apply Read.le_iff.mpr
  intro W Z H
  refine (sees944 c A y hy p W Z).mpr ⟨H.assigns,fun i => ?_⟩
  exact tap941 (hp i) (ht i) (hle i) (H.assigns.typed (hy i)) (sees_tap.mp (H.mono (h i))).2

theorem tail971 [WindowLaws L] (y : D → ∀ j, X j → L.R j)
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    {a r₀ : ℝ} (ha : 0 ≤ a) (h₀ : 0 < r₀)
    (h : ∀ i, Read.tap (up a) (y i) ≤ base) :
    demand944 c A y (fun _ => rise 0 a (Set.Ici r₀)) ≤ base := by
  refine taps971 c A base y hy _ (fun _ => a) (fun _ => ray949 r₀ a h₀)
    (fun _ => ha) ?_ h
  intro i r _
  unfold rise
  split
  · exact max_le ha le_rfl
  exact ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.taps971
#print axioms Erdos366.Skeleton.Neutral.tail971
