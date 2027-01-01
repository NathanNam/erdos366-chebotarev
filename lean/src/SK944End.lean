import SK940End
import SK731End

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

def demand944 (p : D → ℝ → ℝ) : Read L.series A :=
  univ.sup fun i => (L.view c .id 0 (p i)).read (y i)

theorem sees944 (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (p : D → ℝ → ℝ) (W : World L.series) (x : W.Val X) :
    W.Sees (demand944 c A y p) x ↔ W.Assigns A x ∧
      ∀ i, W.Has (L.view c .id 0 (p i)) (fun j q => y i j (x j q)) := by
  rw [demand944,sees_finset_sup]
  exact ⟨fun h => ⟨h.1,fun i => ((sees_read (hy i)).mp (h.2 i (mem_univ i))).2⟩,
    fun h => ⟨h.1,fun i _ => (sees_read (hy i)).mpr ⟨h.1,h.2 i⟩⟩⟩

theorem increase944 [WindowLaws L] [Bose] (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c.I (y i j))
    (p q : D → ℝ → ℝ) (hp : ∀ i, Radial 0 (p i)) (hq : ∀ i, Radial 0 (q i))
    (hle : ∀ i r, 0 < r → p i r ≤ q i r) :
    (demand944 c A y q).UB (demand944 c A y p)
      (∑ i, toll L c.J (fun r => q i r - p i r)) := by
  refine Read.ub_finset_sup fun i _ => ?_
  apply (Probe.read_ub (hy i) _ _).weaken
  rw [ScaledModel.view,ScaledModel.view,Probe.defect_focus _ _ _ c.le,
    Probe.defect_of_ge (L.win_mono (hp i) (hq i) (hle i)),
    len_win _ _ (hq i),len_win _ _ (hp i),toll_sub _ _ (hq i) (hp i)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.demand944
#print axioms Erdos366.Skeleton.Neutral.sees944
#print axioms Erdos366.Skeleton.Neutral.increase944
