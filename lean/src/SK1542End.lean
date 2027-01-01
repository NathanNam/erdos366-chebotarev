import SK1541End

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


open NumberField Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns Erdos366.Paths
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 13500


open Erdos366.RunFactors Erdos366.QuotientTerm Erdos366.CascadeGate Erdos366.TwoCuts
open Erdos366.BaseChange Erdos366.PacketCosts Erdos366.DigitPrice
open Erdos366.RawPacket Erdos366.ShadowGate Erdos366.UniformStep
open Module Erdos366.LinearGate
open scoped NumberField

open Erdos366.RingGate Erdos366.MomentProof Erdos366.ShadowAngles
open Erdos366.Skeleton.Prime

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
  (current : ↥d.positiveMass → Labels E L)

omit [IsGalois ℚ E] in
theorem allowance1542 (hg : 1 ≤ G) :
    (G:ℝ)^(-1:ℝ) + (G:ℝ)^(-2:ℝ)/4 ≤ 5/(4*(G:ℝ)) := by
  have h : 1 ≤ (G:ℝ) := by exact_mod_cast hg
  have hp : 0 < (G:ℝ) := by linarith
  rw [Real.rpow_neg hp.le,Real.rpow_neg hp.le,Real.rpow_one,
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  linarith

omit [IsGalois ℚ E] in
theorem firstSign1542 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G) (j : Fin (G^2)),
      let Q := offers1530 d sys p₀ pr cap Z C shape current r;
      -(Count d:ℝ)*(5/(4*(G:ℝ))) ≤ basal1493 d sys p₀ pr (Q [] j) + error1493 d G := by
  filter_upwards [rawNet1541 d sys p₀ pr cap Z C shape current hp,
    firstComparison1540 d sys p₀ pr cap Z C shape current rep hc,
    eventually_ge_atTop 1] with G lower compare hg r j
  let a := unmarkedArray1540 d sys p₀ pr cap Z C shape current r j
  have hi : (G:ℝ)^6 ≤ (G:ℝ)^250 :=
    pow_le_pow_right₀ (by exact_mod_cast hg) (by decide)
  have he := initialMean1538 d sys p₀ pr a hg _ (fun l hl b c => lower r j b c l hl _ hi)
  exact (mul_le_mul_of_nonpos_left (allowance1542 hg) (neg_nonpos.mpr (Nat.cast_nonneg _))).trans
    (he.trans (compare r j))

omit [IsGalois ℚ E] in
theorem lastOnly1542 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C)
    (hi : ℕ → ℝ) (small : Tendsto (fun G => hi G/(G:ℝ)) atTop (𝓝 0))
    (last : ∀ᶠ G : ℕ in atTop, ∃ r : Run1530 d sys p₀ pr cap Z C shape current G,
      let Q := offers1530 d sys p₀ pr cap Z C shape current r
      ∀ (i : Move1493Wide d G cap) t, (i::t).length = G →
        score1493 d sys p₀ pr (Q t i.j) i.M i.h ≤ hi G) :
    selection1531 d sys p₀ pr cap Z C shape current := by
  refine signs1531 d sys p₀ pr cap Z C shape current rep hc
    (fun _ => -(Count d:ℝ)*(5/4)) hi ?_ ?_
  · simp only [sub_div]
    simpa only [sub_zero] using small.sub
      (tendsto_const_nhds (x := -(Count d:ℝ)*(5/4)) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [last,firstSign1542 d sys p₀ pr cap Z C shape current hp rep hc,
      eventually_ge_atTop 1] with G h h₀ hg
    obtain ⟨r,hr⟩ := h
    refine ⟨r,fun j => ?_,hr⟩
    apply le_trans _ (h₀ r j)
    exact mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (0:ℝ) < 4)
        (le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hg : 1 ≤ (G:ℝ))))
      (neg_nonpos.mpr (Nat.cast_nonneg _))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.allowance1542
#print axioms Erdos366.Skeleton.Neutral.firstSign1542
#print axioms Erdos366.Skeleton.Neutral.lastOnly1542
