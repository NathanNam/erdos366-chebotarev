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


def loss (G : ℕ) (P : ℝ) := 4 / (G:ℝ)^P + (G:ℝ)^(-(P+1))/2

theorem loss_nonneg (G : ℕ) (P : ℝ) : 0 ≤ loss G P := by
  unfold loss
  positivity

theorem loss_le {G : ℕ} (hg : 1 ≤ (G:ℝ)) (P : ℝ) :
    loss G P ≤ 9 / (2 * (G:ℝ)^P) := by
  have h : 0 < (G:ℝ) := by linarith only [hg]
  have u : 0 < (G:ℝ)^P := by positivity
  unfold loss
  rw [Real.rpow_neg h.le, Real.rpow_add_one h.ne']
  have k := one_div_le_one_div_of_le u (le_mul_of_one_le_right u.le hg)
  rw [one_div, one_div] at k
  calc
    _ ≤ 4 / (G:ℝ)^P + ((G:ℝ)^P)⁻¹ / 2 := by gcongr
    _ = _ := by field_simp; ring

/-- Each intermediate price is used twice with opposite signs. -/
theorem chain (f : ℕ → ℝ) {e : ℝ} (m : ℕ)
    (h : ∀ j < m, f j ≤ f (j+1) + e) : f 0 ≤ f m + m * e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Nat.cast_succ]
    linarith only [prev, h m (Nat.lt_succ_self m)]

theorem accumulated {G m d : ℕ} (hg : 1 ≤ (G:ℝ)) (hm : m ≤ G^d) (A : ℝ) :
    (m:ℝ) * loss G (A+d) ≤ 9 / (2 * (G:ℝ)^A) := by
  have h : 0 < (G:ℝ) := by linarith only [hg]
  have hk : (m:ℝ) ≤ (G:ℝ)^d := by exact_mod_cast hm
  have hp : 0 < (G:ℝ)^A := by positivity
  calc
    _ ≤ (G:ℝ)^d * loss G (A+d) := mul_le_mul_of_nonneg_right hk (loss_nonneg _ _)
    _ ≤ (G:ℝ)^d * (9 / (2 * (G:ℝ)^(A+d))) :=
      mul_le_mul_of_nonneg_left (loss_le hg _) (by positivity)
    _ = _ := by rw [Real.rpow_add h,Real.rpow_natCast]; field_simp

theorem level_bound {G m d : ℕ} (hg : 1 ≤ (G:ℝ)) (hm : m ≤ G^d) (A : ℝ) (f : ℕ → ℝ)
    (h : ∀ j < m, f j ≤ f (j+1) + loss G (A+d)) :
    f 0 ≤ f m + 9 / (2 * (G:ℝ)^A) :=
  (chain f m h).trans (add_le_add_right (accumulated hg hm A) _)

end
end Erdos366.UniformStep
