import SK1089End
import SK1162Local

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
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 8100000
set_option maxRecDepth 46000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {M : ScaledModel v κ}
    {X : M.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

/-- Spectral 3721–28. The assigned variable supplies a literal floor tap for
the two frame comparisons. The limit removes their cost in every extension. -/
theorem wirePower1166 (H : ℝ) {d : ℝ} (hd : 0 < d)
    (x : ∀ j, X j → M.B)
    (hx : ∀ᶠ j in M.U, ∀ z, (M.series.lab j).av (x j z) ≤ exp (-(d / M.b j.1)))
    {R : Read M.series A}
    (hR : R.Realizes (fun j => (Leg.power (M.series.lab j) (x j)).atSite (up H))) :
    R.Realizes (fun j => (finite991 (M.series.lab j) (x j) (last999 (M.b j.1))).atSite (up H)) := by
  apply (ProbeCalculus.Internal.Read.realizes_add_tap_zero_iff x).mp
  refine (hR.add_tap_zero x).of_frame ?_
  intro ε hε
  have hlim := (boseCost_tendsto_atTop (dist 0 (up H))).comp (M.tendsto_b.atTop_mul_const hd)
  have hbound : ∀ᶠ j : M.ι in M.U, boseCost (dist 0 (up H)) (M.b j.1*d) ≤ ε := by
    rw [M.eventually_iff]
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm
    exact .of_forall fun _ => le_of_lt hm
  filter_upwards [hx,hbound] with j h₁ h₂
  have hi (z) : (M.series.lab j).av (x j z) ≤ 1 :=
    (h₁ z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos hd (M.b_pos j.1)).le))
  have e := wire1087 (M.b_pos j.1) hd h₁ (f:=0) rfl monotone_const
    (Body.tap (M.series.lab j) 0 (x j)) 0 (up H) (Body.tap_add_self ..)
  rw [Leg.series_zero_pen hi,zero1086] at e
  exact ⟨e.mono h₂, (Body.frameLE_of_le (add_le_add le_rfl
    (Leg.atSite_mono (dominated991 _ _ _ hi) _))).mono hε.le⟩

/-- Spectral 3715–28 with the actual finite exponent range, including zero. -/
theorem hingePower1166 [WindowLaws M] (I : Sector) (H : ℝ) {d : ℝ} (hd : 0 < d)
    (u : M.I → M.B) (hu : ∀ᶠ i in M.u, (M.lab i).av (u i) = exp (-(d/M.b i)))
    (x : ∀ j, X j → M.B)
    (hx : ∀ᶠ j in M.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (M.lab j.1).S j.2) :
    ((M.win I .id 0 (fun r => max 0 (H - d / r))).read (fun j z => M.red j (x j z))
        : Read M.series A).Realizes
      (fun j => (finite991 (M.series.lab j) (fun z => u j.1 * x j z)
        (last999 (M.b j.1))).atSite (up H)) := by
  refine wirePower1166 H hd _ ?_ (M.realizes_hinge (t:=H) (u:=u) hd hu hx)
  rw [M.eventually_iff]
  filter_upwards [hu,M.eventually_iff.mp hx] with m hm h
  filter_upwards [h] with j h' z
  change (M.lab m).av (u m * x (m,j) z) ≤ exp (-(d/M.b m))
  rw [map_mul,← hm]
  exact mul_le_of_le_one_right ((M.lab m).av.nonneg _) ((M.lab m).av_le_one
    ((M.lab m).S_le_O _ (h'.2 z)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.wirePower1166
#print axioms Erdos366.Skeleton.Neutral.hingePower1166
