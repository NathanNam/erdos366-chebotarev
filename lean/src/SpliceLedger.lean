import SpliceBalance
import SpliceTotal

/-! There is a single assignment of scalar prices for the whole history.
Only the central output prices change with the observing class. -/
namespace Global366.SlotEnergy.Component.Splice
open Matrix Chain Volume
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
open Interlace GainLink.Packet
set_option maxHeartbeats 5000000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open GainLink

def coordsPrice (n : ℕ) {S : Type} (r : S → ℝ) (L : ℝ) : Coord n S → ℝ :=
  Sum.elim (fun i => gs n L i.val) r

namespace Net
variable {A : Net K Z n} {L : Aut K → ℝ}

def Balanced (A : Net K Z n) (p : Z → Spec) (cl : Z → Aut K)
    (L : Aut K → ℝ) (v : State Z n) :=
  ∃ r : A.S → ℝ, ∀ z k,
    subtotal (A.incoming p z) (coordsPrice n r 0) k =
    subtotal (A.outgoing v z) (coordsPrice n r (L (cl z))) k

theorem initial (p : Z → Spec) (cl : Z → Aut K) (L : Aut K → ℝ) (n : ℕ) :
    (beginNet K Z n).Balanced p cl L (start p n) := by
  refine ⟨fun _ => 0,fun z k => ?_⟩
  unfold incoming outgoing coordsPrice
  rw [fullSubtotal,fullSubtotal]
  exact congrArg (· + subtotal (fun _ : Empty => 0) (fun _ => 0) k)
    (gs_initial n k ((p z).base n) (L (cl z))).symm

theorem append_balance {e : Event (Aut K)} (x y c d : K) (ha : A.Balanced p cl L v)
    (hr : e.Ready p cl v) :
    (A.add p cl x y c d v e).Balanced p cl L (e.advance p cl v) := by
  obtain ⟨r,h⟩ := ha
  let P : Aut K → Fin (n+1) → ℝ := fun g i => gs n (L g) i.val
  refine ⟨Sum.elim r (lineCost P e p cl),fun z k => ?_⟩
  have hh := h z k
  unfold incoming outgoing coordsPrice at hh ⊢
  dsimp only [add]
  simp only [fullSubtotal] at hh
  erw [fullSubtotal,fullSubtotal,fullSubtotal,fullSubtotal]
  have ht := local_balance P hr z k
  unfold P at ht
  linarith only [hh,ht]

theorem extend_balance (x y c d : K) {es : List (Event (Aut K))}
    (ha : A.Balanced p cl L v) (hr : Runs p cl v es w) :
    (extend p cl x y c d A v es).Balanced p cl L w := by
  induction es generalizing A v with
  | nil =>
    rw [Runs] at hr
    subst w
    exact ha
  | cons e es ih =>
    rw [Runs] at hr
    rw [extend]
    exact ih (append_balance x y c d ha hr.1) hr.2

theorem balanced_matrix (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (L : Aut K → ℝ) (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    (matrix n p cl x y c d (schedule d₀ n J J)).Balanced p cl L (goal p n) :=
  extend_balance x y c d (initial p cl L n) (complete p cl d₀ hj he)

end Net
end
end Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice
#print axioms Net.balanced_matrix
