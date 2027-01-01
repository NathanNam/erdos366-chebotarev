import DD12Size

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

theorem height_ok (G : ℕ) : 0 ≤ marker G := by unfold marker; positivity

def item (v : Label B s) : Raw (lengthOf B) β E :=
  (position B s a v, filler (pairOf B s v.1) (marker G) (height_ok G) (member B s a v).2)

theorem item_local (v : Label B s) : Local G (item B s a v).2 :=
  filler_local B.good B.hc B.ok B.blank B.he (in_pool B s a v) (height_ok G)

theorem item_width (t : Fin (lengthOf B) → ℝ) (v : Label B s) :
    width (shift t (item B s a v)) = amount B s v.1 := by
  have h : 0 < span (member B s a v).2 := by
    rw [span_eq]
    exact lt_of_lt_of_le zero_lt_one (amount_ge B s v.1)
  rw [width_shift]
  exact (filler_width (pairOf B s v.1) (height_ok G) h).trans (span_eq B s a v)

/-- One selected split prime for a run. We require only one
specified pulled-back prime ideal to be principal. -/
def Near (b : Block B s) (q : ℕ) : Prop :=
  q.Prime ∧ Split E q ∧ (∃ v : PPlace E q, (primeAt v (pairOf B s b).2).IsPrincipal) ∧
    amount B s b ≤ log q ∧ log q ≤ amount B s b + grain G

theorem singles (t : Fin (lengthOf B) → ℝ) (hl : 1 ≤ log G)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8)
    (b : Block B s) {q : ℕ} (near : Near B s b q) :
    Singles G (top k (log G)) (fun _ => q)
      (fun τ => [shift t (item B s a (b,τ))]) := by
  obtain ⟨hp,sp,⟨v,pr⟩,lo,hi⟩ := near
  refine ⟨q,v,(pairOf B s b).1,(pairOf B s b).2,fun τ => shift t (item B s a (b,τ)),
    hp,sp,pr,prime_size B s b hl big hi,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,?_,?_⟩
  · intro τ; rw [item_width]; exact lo
  · intro τ; rw [item_width]; exact hi

end
end Erdos366.SingleRuns
