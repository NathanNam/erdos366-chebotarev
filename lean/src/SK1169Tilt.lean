import SK1165Zero
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure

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


open Finset WindowPrice Profile
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
variable {v : FinPlace E} {κ : ℝ} (M : ScaledModel v κ) {X : Type} {A : Env X}

theorem cancel1169 (B : Band) (h s d : ℝ) (hd : 0 ≤ d) (r : ℝ) (hr : 0 < r) :
    max 0 (B.lid 0 h (s+d) r - d/r) = B.lid 0 h s r := by
  have ht : 0 ≤ d/r := div_nonneg hd hr.le
  by_cases he : r ∈ B
  · rw [B.lid_of_mem _ _ _ he,B.lid_of_mem _ _ _ he,add_div,← add_assoc]
    rcases le_total 0 (h + s / r + d / r) with hh | hh
    · rw [max_eq_right hh,add_sub_cancel_right]
    · rw [max_eq_left hh,max_eq_left (sub_nonpos.mpr ht),max_eq_left (by linarith)]
  rw [B.lid_of_notMem _ _ _ he,B.lid_of_notMem _ _ _ he,max_eq_left (sub_nonpos.mpr ht)]

variable [Finite X] [Nonempty X] [M.WindowLaws]
omit [IsGalois ℚ E] in
theorem multiply1169 (w u : Win E A) (a : 𝓞 E) (ha : a ≠ 0) (hc : u.cut = w.cut)
    (hx : ∀ z, u.x z = a * w.x z) (B : Band) (h s : ℝ) :
    u.read M B h (s + κ * (-Real.log (v.abv a))) = w.read M B h s := by
  refine Read.ext fun W x _ => ?_
  rw [Win.sees_read,Win.sees_read,hc]
  have he : (fun j ω => u.x (x j ω)) = a • (fun j ω => w.x (x j ω)) := by
    funext j ω
    exact hx _
  rw [he,ScaledModel.RealizesProfile.smul_iff (B.window_lid ..).toRadial ha]
  have hn := (M.val_glob ha).nonneg
  have h₁ := (B.window_lid 0 h (s + κ * (-Real.log (v.abv a)))).toRadial.tilt hn
  have h₂ := (B.window_lid 0 h s).toRadial
  exact and_congr_right fun _ => ⟨fun q => q.mono h₁ h₂ fun r hr =>
      (cancel1169 B h s _ hn r hr).ge,
    fun q => q.mono h₂ h₁ fun r hr => (cancel1169 B h s _ hn r hr).le⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cancel1169
#print axioms Erdos366.Skeleton.Neutral.multiply1169
