import CX11Apply

namespace Erdos366.UniformStep
open Erdos366.DigitLifts Erdos366.SourceCost

noncomputable section
open Erdos366.PacketCosts
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Module Erdos366.LinearGate Erdos366.DigitPrice Erdos366.ReturnGate
open Erdos366.RestoreGate Erdos366.SplitDigits Erdos366.ShadowHeight
open Erdos366.WidthRange Erdos366.RawPacket Erdos366.RingGate
set_option maxHeartbeats 10500000
set_option maxRecDepth 11500
open Erdos366.RawPacket Erdos366.ShadowField Erdos366.ShadowProduct
open Erdos366.RingGate Erdos366.ImageGate

open Erdos366.SameGate Erdos366.BillGate Erdos366.LiteralGate Erdos366.BillIdentity
open Erdos366.PacketFamily

open Erdos366.MarkerFee

open OAI.NumberTheory.Beal.Profile
open Erdos366.FreshGate (raw)
open scoped NumberField


variable {β E : Type} [Field E] [NumberField E] {G p : ℕ}
  {R : List (Entry β E)} {c : β → ℝ} {l : β} {g : Gal(E/ℚ)}

def width (r : Entry β E) := Real.log (r.hi / r.lo)

/-- Filter by the pair, keeping every occurrence. -/
def pieces (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) :=
  R.filter (fun r => decide (r.leaf = l ∧ r.aut = g))

theorem piece_mem {r : Entry β E} :
    r ∈ pieces R l g ↔ r ∈ R ∧ r.leaf = l ∧ r.aut = g := by
  simp only [pieces, List.mem_filter, decide_eq_true_eq]

theorem piece_total (R : List (Entry β E)) (l : β) (g : Gal(E/ℚ)) :
    nominal R l g = ((pieces R l g).map width).sum := by
  unfold nominal pieces
  induction R with
  | nil => rfl
  | cons r R ih =>
    by_cases h : r.leaf = l ∧ r.aut = g
    · simp [h, ih, width]
    · simp [h, ih]

theorem period_translate {T : ℝ} (ht : 0 < T) (a x : ℝ) :
    ∃ n : ℤ, a ≤ x + n * T ∧ x + n * T < a + T := by
  refine ⟨⌈(a-x)/T⌉,?_,?_⟩
  · linarith only [(div_le_iff₀ ht).mp (Int.le_ceil ((a-x)/T))]
  · have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((a-x)/T)) ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    linarith only [h]

theorem log_edges (pos : ∀ a, 0 < c a) (r : Entry β E) (ε : ℝ) :
    Real.log (bottom c ε r) = Real.log (c r.leaf) + Real.log r.lo - ε ∧
    Real.log (upper c ε r) = Real.log (c r.leaf) + Real.log r.lo + width r + ε := by
  have hi := r.pos.trans_le r.order
  unfold Erdos366.SourceCost.bottom Erdos366.SourceCost.upper Erdos366.UniformStep.width
  rw [Real.log_mul (mul_pos (pos _) r.pos).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (pos _) hi).ne' (Real.exp_pos _).ne',
      Real.log_mul (pos _).ne' r.pos.ne', Real.log_mul (pos _).ne' hi.ne',
      Real.log_exp, Real.log_exp, Real.log_div hi.ne' r.pos.ne']
  constructor <;> ring

end
end Erdos366.UniformStep
