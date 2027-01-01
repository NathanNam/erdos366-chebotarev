import W68BackRead
import H68Profiles

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {n J L m : ℕ} {b : Set ℝ}
open Erdos366.Sep Erdos366.Raise
variable (I : Sector)
variable [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)

/-- The ordinary reading spends the whole length bound on a subperiod. -/
theorem subperiod_back
    (hφ : ∀ t : ℕ, ∀ᶠ i in Z.U, φ i (t : ModO E (p^L)) = (t : Out Z L i))
    (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L) (hm : L < m)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    {s : Set ℝ} (hi : Inside p s) (hs : ∀ r, 0 < r → r ∉ s → f r = 0)
    (hforward : firstWin Z I L f φ ≤ arithmetic Z I ι σ 0 1 L m f) :
    arithmetic Z I ι σ 0 1 L m f ≤ firstWin Z I L f φ := by
  have hu := (profile_laws Z I ι σ 0 hκ (le_refl 1) hn (le_refl 1)
    (by omega : 1+n-1 ≤ L) hm hb hf.1 hf.2.1 hf.2.2).1.1
  rw [up_zero,Probe.cap_zero,Nat.cast_one,one_mul] at hu
  apply Probe.defect_le_zero.mp
  rw [Probe.defect_of_ge hforward,sub_nonpos]
  exact hu.trans (first_lower Z I φ hφ hκ hn hl hb hf hi hs)

/-- Split into subperiods, then use finite joins on the jet side and
monotonicity on the ordinary side. No simplicity assumption on b is needed. -/
theorem backward
    (hφ : ∀ t : ℕ, ∀ᶠ i in Z.U, φ i (t : ModO E (p^L)) = (t : Out Z L i))
    (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L) (hm : L < m)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    (hforward : ∀ g, Admissible b (top v.resPrime n L m) g →
      firstWin Z I L g φ ≤ arithmetic Z I ι σ 0 1 L m g) :
    arithmetic Z I ι σ 0 1 L m f ≤ firstWin Z I L f φ := by
  have hq := prime_gt v.resPrime
  obtain ⟨S,hS,hcover⟩ := band_cover hq hb
  have hx : 0 ≤ top v.resPrime n L m := by
    have := Real.log_pos hq
    unfold top
    positivity
  let F := fun i => Sep.piece p i f
  have hF : ∀ i ∈ S, Admissible b (top v.resPrime n L m) (F i) :=
    fun i _ => hf.cut hx hq i
  have hf' := high_ok hb hx hF
  have he : arithmetic Z I ι σ 0 1 L m f = arithmetic Z I ι σ 0 1 L m (Sep.high S F) := by
    unfold arithmetic
    rw [base_shift,base_shift,base_ae Z I _ _ _ hκ hf.1 hf'.1 (recover_profile hS hf hcover)]
  rw [he,merge_all Z I ι σ 0 hκ (le_refl 1) hn (le_refl 1) (by omega) hm hb S F hF,
    stack,dite_eq_left hS]
  refine Finset.sup'_le _ _ (fun i hi => ?_)
  have hd := hF i hi
  have hs : Inside p (Ico ((p:ℝ)^i) ((p:ℝ)^(i+1 : ℤ))) := by
    rw [zpow_add₀ (zero_lt_one.trans hq).ne',zpow_one,mul_comm]
    exact inside_interval hq (zpow_pos (zero_lt_one.trans hq) i)
  refine (subperiod_back Z I ι σ φ hφ hκ hn hl hm hb hd hs
    (fun _ _ h => indicator_of_notMem h _) (hforward _ hd)).trans ?_
  unfold firstWin lowerWin
  apply Probe.pull_mono
  refine Probe.push_mono (fun _ => Red.surj _) ?_
  simp only [div_eq_inv_mul]
  have hk := inv_pos.mpr hκ
  apply Z.win_mono (hd.1.dilate hk).toRadial (hf.1.dilate hk).toRadial
  intro r hr
  unfold F Sep.piece Set.indicator
  split
  · exact le_rfl
  · exact hf.1.le (mul_pos hk hr)

end
end Erdos366.First
