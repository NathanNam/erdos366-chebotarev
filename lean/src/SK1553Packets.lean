import SK1546End
import SK1547End
import SK1540End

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
open Erdos366.UniformStep (grain pad grain_le pad_budget)
set_option maxRecDepth 22000
set_option maxHeartbeats 12500000

omit [IsGalois ℚ E] in
theorem priceLimit1553 :
    ∀ᶠ G : ℕ in atTop, ∀ h : ℝ, h ∈ Set.Icc 0 ((G:ℝ)^250) →
      h * ((Fintype.card L:ℝ) * eta1547 E C G) + (G:ℝ)^(-2:ℝ)/4 ≤ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), Erdos366.UniformStep.log_large 304,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((Fintype.card L:ℝ) * C * Fintype.card Gal(E/ℚ)))]
    with G hG hlog hsize
  intro h hh
  let δ := (Fintype.card L:ℝ) * eta1547 E C G
  have hg : 0 < (G:ℝ) := Nat.cast_pos.mpr hG
  have hl : 1 ≤ Real.log G := le_trans (by norm_num) hlog
  have B := pad_budget (P:=0) hg hl (by simpa using hlog)
  rw [zero_add,zero_add,show (301:ℝ) = ((301:ℕ):ℝ) by norm_num,Real.rpow_natCast] at B
  have small : δ ≤ 1/(G:ℝ)^301 := by
    refine le_trans ?_ B
    unfold δ eta1547 toll1547
    have hn := mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ (G:ℝ) * grain G from mul_nonneg hg.le (Real.exp_pos _).le)
    have le := mul_le_mul_of_nonneg_left (grain_le hl) (sq_nonneg (G:ℝ))
    have pos := mul_nonneg (sq_nonneg (G:ℝ)) (Erdos366.UniformStep.pad_pos G).le
    linarith only [hn,le,pos]
  have h₁ : 1 ≤ (G:ℝ) := by exact_mod_cast (show 1 ≤ G from hG)
  have h₀ : h * δ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left small hh.1).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (G:ℝ)^301),one_mul]
    exact hh.2.trans (pow_le_pow_right₀ h₁ (by decide))
  have h₂ : (G:ℝ)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)
  change h * δ + _ ≤ _
  linarith

omit [IsGalois ℚ E] in
theorem terminalPackets1553 :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let p := (offers1530 d sys p₀ pr cap Z C shape current r t j).p
      ∀ (a : Fin p.A) (c : Alphabet d) (l : ℕ) (h : ℝ), h ∈ Set.Icc 0 ((G:ℝ)^250) →
        pieceNet228 d p sys pr l h a c ≤ h * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c + 2 := by
  filter_upwards [priceLimit1553 (L:=L) (E:=E) C] with G limit r t ht j p a c l h hh
  let start := fun w => toFrame1505 (r.start (reserveIndex1513 d w))
  let U := pre1540 d sys p₀ pr cap Z C shape current r
  let b := arr1509Wide d r.B (letter1518 d) r.F r.M start p₀ U t j a c
  have widths := vector1547 d sys p₀ pr cap Z C shape current r t ht j a c
  have hcost := terminalPiece1546 d p a c h sys pr l b rfl rfl HEq.rfl
    r.ord r.labels₀ r.ready r.dep.le r.centered (reserveDepth d p₀ G)
    ((Fintype.card L:ℝ) * eta1547 E C G) hh widths
  exact hcost.trans (add_le_add le_rfl (limit h hh))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.priceLimit1553
#print axioms Erdos366.Skeleton.Neutral.terminalPackets1553
