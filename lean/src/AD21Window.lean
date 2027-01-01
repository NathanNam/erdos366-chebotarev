import AC21Actual
import AB20End

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

theorem band_inside (q' : Nat.Primes) : Inside (q'.val : ℝ) (Cells.base q') := by
  simpa only [Cells.base,mul_one] using inside_interval (prime_gt q') zero_lt_one

theorem band_area (q' : Nat.Primes) (t : ℝ) :
    (∫ z, Cells.depth (Cells.base q') t z ∂logHaar) = t * Real.log q'.val := by
  rw [Cells.depth,Cells.base,integral_indicator measurableSet_Ico,setIntegral_const,
    logHaar_real_Ico zero_lt_one (prime_gt q').le,Real.log_one,sub_zero,smul_eq_mul,mul_comm]

theorem literal_full (l : ℕ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Columns.Fits Z (l+1) (zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t))) :
    ((master Z I hf).pull (literal Z (l+1))).raw = Probe.tap (up t) := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) d) hκ
  have hu : ∀ᵐ z ∂logHaar, zoomed v.resPrime κ d (Cells.depth (Cells.base v.resPrime) t) z ≤ t := by
    refine Eventually.of_forall fun z => ?_
    exact Set.indicator_le_self' (fun _ _ => ht) _
  have hb := Tile.raw_upper Z I (l+1)
    ((depth_window (Cells.base_band v.resPrime) ht).dilate hd) ht hu
  refine Probe.eq_of_len ?_ ?_
  · rw [BProbe.raw_pull]
    refine (Probe.pull_mono _ hb).trans ?_
    exact Probe.le_iff.mpr fun _ _ hx => World.has_pull.mpr
      ⟨hx.mono (Probe.tap_mono (by simp [ht])),hx.post_tap (fun i => literal Z (l+1) i)⟩
  · rw [← BProbe.scale_cap,saturate Z I l hf ((band_inside v.resPrime).dilate hd)
      (fun r _ hr => indicator_of_notMem
        (show ((p:ℝ)^d / κ)*r ∉ Cells.base v.resPrime from hr) (fun _ => t)),
      Columns.capacity]
    unfold zoomed
    rw [logHaar_integral_mul hd,band_area,Probe.len_tap,Asymptotic.mk_const,
      BProbe.scale_apply,Sector.dot_up,Nat.card_eq_fintype_card,ZMod.card,Nat.cast_pow,
      Real.log_pow]
    congr 1
    ring

end
end Erdos366.Depth
