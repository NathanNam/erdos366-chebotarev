import DD12Piece

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
open scoped Classical
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits
variable {β E : Type} [Field E] [NumberField E] {G k e : ℕ}

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

/-- Uniform estimate in the pattern and the pair. In particular this
identifies the scale needed in the short-interval prime input. -/
theorem amount_bounds (b : Block B s) :
    |amount B s b * e - (log G)^8| ≤ 3+B.C := by
  let i := pairOf B s b
  let g := group B s b
  have h := abs_le.mp (B.good.2.2.2 g)
  have l := pattern_total B.hc (B.ok i g.castSucc)
  have r := pattern_total B.hc (B.ok i g.succ)
  have ep : (e:ℝ) ≠ 0 := by exact_mod_cast B.he.ne'
  rw [amount,step,div_mul_cancel₀ _ ep]
  change |cumulative B.P B.R i g.succ.val - cumulative B.P B.R i g.castSucc.val -
    (log G)^8| ≤ _
  rw [at_symbol,at_symbol]
  exact abs_le.mpr ⟨by linarith only [h.1,l.1,r.2],by linarith only [h.2,l.2,r.1]⟩

theorem prime_size {q : ℕ} (b : Block B s)
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8)
    (short : log q ≤ amount B s b + grain G) :
    log q + Erdos366.RunFactors.budget E ≤ top k (log G) := by
  have one : (1:ℝ) ≤ e := by exact_mod_cast B.he
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.zero_lt_of_lt (group B s b).isLt
  have eps : grain G ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans hl) 3))
  have cmp := le_mul_of_one_le_right (zero_le_one.trans (amount_ge B s b)) one
  have lo : 0 ≤ (log G)^8 := by positivity
  unfold top
  linarith only [short,eps,big,cmp,(abs_le.mp (amount_bounds B s b)).2,
    mul_le_mul_of_nonneg_right k1 lo]

theorem eventual_room (C : ℝ) (E : Type) [Field E] [NumberField E] :
    ∀ᶠ G : ℕ in atTop, 1 ≤ log G ∧ C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8 := by
  filter_upwards [thresholds 0 0 (C + Erdos366.RunFactors.budget E)] with G h
  exact ⟨h.2.1,by linarith only [h.2.2.1,Nat.cast_nonneg (α:=ℝ) 0]⟩

end
end Erdos366.SingleRuns
