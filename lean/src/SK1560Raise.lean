import SK1555End
import H68Floor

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


open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Finset
variable {v : FinPlace E} {κ H u w : ℝ} {Z : ScaledModel v κ} {I : Sector}
    {g : Gal(E/ℚ)} {q N r s : ℕ} {W : World Z.series}
open Erdos366.Raise
variable {a : ℝ}

theorem raised1560 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (ha : 0 ≤ a) {X : W.Val (fun _ => 𝓞 E)}
    (hx : HasCell211 Z I g q r s u w H W X) (ht : W.At (up a) X) :
    W.Has (arithmetic Z I (incl v) g a q r s (rise 0 (H-a) (Set.Ico u w)))
      (fun j ω => modO (v.resPrime.val^r) (X j ω)) := by
  have hlow : lowered (a-0) (rise 0 H (Set.Ico u w)) = rise 0 (H-a) (Set.Ico u w) := by
    funext z
    unfold lowered
    by_cases hz : z ∈ Set.Ico u w
    · rw [rise_of_mem _ _ hz,rise_of_mem _ _ hz,max_eq_right hH,sub_zero]
    · rw [rise_of_notMem _ _ hz,rise_of_notMem _ _ hz,sub_zero,max_eq_left (sub_nonpos.mpr ha)]
  have h := raise_floor Z I (incl v) g ha hκ hs hn (by omega : 0 < r) hr
    (isBand_Ico hu w) (lowProfile211 hu hH he)
  rw [hlow] at h
  rw [← h]
  exact World.has_sup.mpr ⟨hx,World.has_tap.mpr
    ⟨World.Has.typed hx,ht.map (fun _ => modO (v.resPrime.val^r))⟩⟩

theorem difference1560 (hκ : 0 < κ) (hq : 1 ≤ q) (hn : 1 ≤ N)
    (hr : q+N-1 ≤ r) (hs : r < s) (hu : 0 < u) (hH : 0 ≤ H)
    (he : w*H ≤ Erdos366.Rho.top v.resPrime N r s)
    (D : 𝓞 E) (huD : ∀ b : PPlace E v.resPrime.val, b.val.abv (D:E) = 1)
    {X Y : W.Val (fun _ => 𝓞 E)} (hx : HasCell211 Z I g q r s u w H W X)
    (ht : W.HasTapMod (.full I) H 0 (fun j ω => X j ω + D * Y j ω)) :
    HasCell211 Z I g q r s u w H W Y := by
  apply recover1555 hκ hq hn hr hs hu hH he D huD
  have hz := cellExact211 Z I g q r s u w H hκ hu hH ht
  refine World.Has.congr (cellSub211 hz hx) (.of_forall fun j => funext fun ω => ?_)
  simp only [add_sub_cancel_left]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raised1560
#print axioms Erdos366.Skeleton.Neutral.difference1560
