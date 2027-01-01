import SK946End
import SK947End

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
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 6000000
set_option maxRecDepth 31000

theorem bill948 [WindowLaws L] [Bose] (base : Read L.series A)
    (z : Fin (N+1) → D → ∀ j, X j → L.R j)
    (hz : ∀ k i, ∀ᶠ j in L.U, (A j).Typed c.I (z k i j))
    (G F : Fin (N+1) → D → ℝ → ℝ) (w : Fin (N+1) → D → ℝ)
    (hG : ∀ k i, Radial 0 (G k i)) (hF : ∀ k i, Radial 0 (F k i))
    (hw : ∀ k i, 0 ≤ w k i)
    (ht : demand944 c A (z (Fin.last N)) (G (Fin.last N)) ≤ base)
    (hs : ∀ k : Fin N, demand944 c A (z k.castSucc) (G k.castSucc) ≤
      base ⊔ demand944 c A (z k.succ) (raise945 (G k.succ) (F k.succ) (w k.succ))) :
    (base ⊔ demand944 c A (z 0) (fun i r => max 0 (F 0 i r - w 0 i/r))).UB base
      (∑ k, fee945 L c (G k) (F k) (w k)) := by
  have hm := cascade946 A base (fun k => demand944 c A (z k) (G k))
    (fun k => demand944 c A (z k) (raise945 (G k) (F k) (w k)))
    (fun k => fee945 L c (G k) (F k) (w k))
    (fun k => pay945 c A (z k) (hz k) (G k) (F k) (w k) (hG k) (hF k) (hw k)) hs ht
  refine hm.mono (sup_le_sup le_rfl ?_) le_rfl
  unfold demand944
  refine Finset.sup_le fun i hi => le_trans (Probe.read_mono (hz 0 i) ?_) (Finset.le_sup (f:=fun i => (L.view c .id 0 (raise945 (G 0) (F 0) (w 0) i)).read (z 0 i)) hi)
  exact view_mono ((hF 0 i).tilt (hw 0 i)) ((hG 0 i).sup ((hF 0 i).tilt (hw 0 i)))
    fun _ _ => le_max_right ..

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bill948
