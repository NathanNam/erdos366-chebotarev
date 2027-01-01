import F22Shape
import F22Mono

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ} {t : ℝ}
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}

theorem support_ae (hi : ImageLaws ρ) (v : FinPlace ℚ) :
    ∀ᵐ q ∂(ρ v : Measure (LocalPair A v 1)), q ∈ (ρ v : Measure (LocalPair A v 1)).support :=
  ae_iff.mpr (hi v).1

theorem loss_nonneg (hd : Dominates G ρ) (T : Test A) {q : LocalPair A v 1}
    (hq : q ∈ (ρ v : Measure (LocalPair A v 1)).support) (ht : 0 < t) :
    0 ≤ priceLoss G T q t := by
  rw [priceLoss_eq G T q ht]
  apply sub_nonneg.mpr
  have h := hd v q hq t ht T.sites T.entries T.integral
  have ha : (localValue (changeScale ht q)).val T.sites T.entries ≠ ⊥ :=
    mt (localValue (changeScale ht q)).zero.mp T.nz
  have hu {a b : WithBot ℝ} (ha : a ≠ ⊥) (h : a ≤ b) : a.unbotD 0 ≤ b.unbotD 0 := by
    cases a <;> cases b <;> simp_all only [WithBot.unbotD_coe, WithBot.coe_le_coe, le_bot_iff, ne_eq, not_true_eq_false, WithBot.coe_ne_bot, not_false_eq_true]
  exact hu ha h

theorem loss_mono (hd : Dominates G ρ) (T : Test A) {q : LocalPair A v 1}
    (hq : q ∈ (ρ v : Measure (LocalPair A v 1)).support) :
    MonotoneOn (priceLoss G T q) (Set.Ioi 0) ∧
    AntitoneOn (fun t => priceLoss G T q t / t) (Set.Ioi 0) :=
  concave_rates (loss_concave G T q) (fun _ ht => loss_nonneg hd T hq ht)

theorem loss_cont (G : Functional circleWidth (trivAV A)) (T : Test A) (ht : 0 < t) :
    Continuous (fun q : LocalPair A v 1 => priceLoss G T q t) := by
  simp only [priceLoss_eq G T _ ht]
  exact (gap_cont G T).comp (scale_cont ht)

end
end Erdos366.Prices.Laws
