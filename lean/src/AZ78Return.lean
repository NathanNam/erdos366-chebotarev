import AZ78Pair


namespace Erdos366.GuardShift
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
variable {α : Type} {u : Ultrafilter α} {f : ℝ → Asymptotic u → Prop}
    {M L : ℝ} {x y : ℝ} {p q : Asymptotic u}

/-- At two specified gradients the price of the first list is also the price
of the second. No agreement elsewhere is used. -/
def Matches (f g : ℝ → Asymptotic u → Prop) (Z : ℝ) :=
  ∀ x p, (x = Z ∨ x = 2*Z) → f x p → g x p

theorem double_bound (p q r : Asymptotic u)
    (h : q ≤ (1/2:ℝ) • p + (1/2:ℝ) • r) : q + q - r ≤ p := by
  have v := smul_le_smul_of_nonneg_left h (show (0:ℝ) ≤ 2 by norm_num)
  rw [two_smul ℝ q,smul_add,smul_smul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,
    one_smul,one_smul] at v
  exact sub_le_iff_le_add.mpr v

/-- Lower bound at the origin, before any passage to standard parts. -/
theorem return_bound {g : ℝ → Asymptotic u → Prop} (a : Curve f) (b : Curve g) {R Z : ℝ}
    (hz : 0 ≤ Z) (match_at : Matches f g Z) (hg : Growth g M L)
    (hl : 0 ≤ L) (base : Origin g R) : Origin f (R - 2*L*Z) := by
  obtain ⟨v,w,ev,ew,lo,up⟩ := b.two_prices hz hg hl base
  obtain ⟨q,hq,_⟩ := a.1 Z
  obtain ⟨r,hr,_⟩ := a.1 (2*Z)
  intro p hp
  have mid := a.2.2 (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num) hp hr
    (show f ((1-1/2)*0+1/2*(2*Z)) q by convert hq using 2; ring)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at mid
  refine le_trans ?_ (double_bound _ _ _ mid)
  rw [← ev q (match_at _ _ (.inl rfl) hq),← ew r (match_at _ _ (.inr rfl) hr),
    ← map_add,← map_sub,Asymptotic.const_le]
  linarith only [lo,up]

end
end Erdos366.GuardShift
