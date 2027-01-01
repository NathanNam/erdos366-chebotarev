import SK944End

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
    (A : ∀ j, Env (X j)) (y : D → ∀ j, X j → L.R j)
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000

variable [WindowLaws L] [Bose]

def raise945 (p f : D → ℝ → ℝ) (w : D → ℝ) (i : D) (r : ℝ) :=
  max (p i r) (max 0 (f i r - w i/r))

def fee945 (L : ScaledModel v κ) (c : Cut) (p f : D → ℝ → ℝ) (w : D → ℝ) :=
  ∑ i, toll L c.J (fun r => max 0 (f i r - p i r - w i/r))

theorem pay945 (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (p f : D → ℝ → ℝ) (w : D → ℝ) (hp : ∀ i, Radial 0 (p i))
    (hf : ∀ i, Radial 0 (f i)) (hw : ∀ i, 0 ≤ w i) :
    (demand944 c A y (raise945 p f w)).UB (demand944 c A y p) (fee945 L c p f w) := by
  refine (increase944 c A y hy p (raise945 p f w) hp
    (fun i => (hp i).sup ((hf i).tilt (hw i))) (fun _ _ _ => le_max_left ..)).weaken ?_
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  unfold toll
  refine congrArg _ (funext fun k => ?_)
  refine MeasureTheory.integral_congr_ae ((μ_ae_pos _ _ _).mono fun r hr => ?_)
  dsimp only [raise945]
  rw [← max_assoc,max_eq_left ((hp i).le hr),← max_sub_sub_right,sub_self,sub_right_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raise945
#print axioms Erdos366.Skeleton.Neutral.fee945
#print axioms Erdos366.Skeleton.Neutral.pay945
