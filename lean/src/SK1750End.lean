import SK1749End
import SK1748End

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
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

omit [IsGalois ℚ E] in
theorem margin1750 {G l : ℕ} (hg : 3 ≤ G) (hl : l < G) (m : ℕ) :
    (G:ℝ)^(-((m+3:ℕ):ℝ)) + ((l:ℝ)+1) * (5 * (G:ℝ)^(-((m+3:ℕ):ℝ))) ≤ tiny m G := by
  have h : (3:ℝ) ≤ G := by exact_mod_cast hg
  have e : (l:ℝ)+1 ≤ G := by exact_mod_cast (show l+1 ≤ G from hl)
  have g : 0 < (G:ℝ) := by linarith
  have hi : 1+5*((l:ℝ)+1) ≤ (G:ℝ)^3 := by
    have q : 9 ≤ (G:ℝ)^2 := by nlinarith only [h]
    nlinarith only [h,e,mul_le_mul_of_nonneg_left q g.le]
  rw [Real.rpow_neg g.le,Real.rpow_natCast,tiny,pow_add]
  field_simp
  nlinarith only [hi]

omit [IsGalois ℚ E] in
theorem zero1750 (hp : splitSequence E pr p₀) (rep : Represents sys Z) (hc : 1 ≤ C) (m : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (r : Run1530 d sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide d G cap)), t.length < G → ∀ j : Fin (G^2),
      let Q := schedule1530 d sys p₀ pr cap Z C shape current r t j
      ∀ (l : ℕ), l ≤ 2 * G^40 → ∀ (a : Fin Q.p.A) (c : Alphabet d),
        |pieceNet228 d Q.p sys pr l 0 a c| ≤ tiny m G := by
  filter_upwards [eventually_ge_atTop 3,
    rawZero1749 d sys p₀ pr cap Z C shape current hp ((m+3:ℕ):ℝ),
    walk1748 d sys p₀ pr cap Z C shape current rep hc ((m+3:ℕ):ℝ)] with G hg init walk
  intro r t ht j Q l hl a c
  obtain ⟨i,b,u,h⟩ := walk r t ht j l 0 ⟨le_rfl,by positivity⟩ a c
  have low := (abs_le.mp (init r i b u l hl)).1
  have upper := zeroUpper1747 d Q.p sys pr l a c
  have slack := margin1750 hg ht m
  refine abs_le.mpr ⟨?_,upper.trans (by unfold tiny; positivity)⟩
  linarith only [low,h,slack]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.margin1750
#print axioms Erdos366.Skeleton.Neutral.zero1750
