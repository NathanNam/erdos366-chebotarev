import CY11Rates
import CY11Arc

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

theorem pad_le (G : ℕ) : pad G ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- Unexpanded bands have a logarithmic gap of at least 2G. -/
def Separate {K : Type} (G : ℕ) (c : β → ℝ) (R₀ : K → List (Entry β E))
    (R : List (Entry β E)) :=
  ∀ a, ∀ r ∈ R₀ a, ∀ t ∈ R,
    Real.log (c t.leaf * t.hi) + 2*G ≤ Real.log (c r.leaf * r.lo)

theorem padded_gap {r t : Entry β E} (hg : 2 ≤ (G:ℝ)) (pos : ∀ i, 0 < c i)
    (gap : Real.log (c t.leaf * t.hi) + 2*G ≤ Real.log (c r.leaf * r.lo)) :
    Erdos366.SourceCost.upper c (pad G) t * Real.exp G ≤ bottom c (pad G) r := by
  have h₁ := mul_pos (pos t.leaf) (t.pos.trans_le t.order)
  have h₂ := mul_pos (pos r.leaf) r.pos
  unfold Erdos366.SourceCost.upper bottom
  apply (Real.log_le_log_iff (mul_pos (mul_pos h₁ (Real.exp_pos _)) (Real.exp_pos _))
    (mul_pos h₂ (Real.exp_pos _))).mp
  rw [Real.log_mul (mul_pos h₁ (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul h₁.ne' (Real.exp_pos _).ne',Real.log_mul h₂.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,Real.log_exp]
  linarith only [hg,gap,pad_le G]

theorem separator {K : Type} {R₀ : K → List (Entry β E)} (hg : 2 ≤ (G:ℝ))
    (pos : ∀ i, 0 < c i) (nonempty : R ≠ []) (gap : Separate G c R₀ R) :
    ∃ M : ℝ, 0 < M ∧ (∀ a, ∀ r ∈ R₀ a, M * Real.exp G ≤ bottom c (pad G) r) ∧
      ∀ t ∈ R, Erdos366.SourceCost.upper c (pad G) t ≤ M := by
  have h : R.toFinset.Nonempty := by
    obtain ⟨t,L,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    exact ⟨t,by simp⟩
  obtain ⟨t,ht,maximal⟩ :=
    Finset.exists_max_image R.toFinset (Erdos366.SourceCost.upper c (pad G)) h
  exact ⟨Erdos366.SourceCost.upper c (pad G) t,mul_pos (mul_pos (pos t.leaf) (t.pos.trans_le t.order)) (Real.exp_pos _),
    fun a r hr => padded_gap hg pos (gap a r hr t (List.mem_toFinset.mp ht)),
    fun u hu => maximal u (List.mem_toFinset.mpr hu)⟩

end
end Erdos366.UniformStep
