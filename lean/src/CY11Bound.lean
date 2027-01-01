import CY11Move
import CY11Size
import CY11Sum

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


variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {L : ScaledModel v 0}
  {S : WindowPrice.System E} {C : ℝ} {D n s G : ℕ}

/-- A single threshold works for all pairs, all placement lengths and
permutations, all permitted tests and all packet counts at these bounds. -/
theorem uniform_step (repr : Represents S L) (hc : 0 < C) (D n s : ℕ) (P : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ q q' : Stage E G, Move C D n s q q' →
      bounded L q ∧ bounded L q' ∧ price L q ≤ price L q' + loss G P := by
  filter_upwards [source_step repr D (n+2) (s+1) P,field_threshold E,log_large (P+304),
    log_large 1,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)]
    with G bound base cutoff hl hcg
  have hg : 4 ≤ (G:ℝ) := base.1
  have h₂ : 2 ≤ (G:ℝ) := by linarith only [hg]
  have h₁ : 1 ≤ (G:ℝ) := by linarith only [hg]
  have gp : 0 < (G:ℝ) := hc.trans_le hcg
  intro q q' mv
  cases mv with
  | @step β K X _ _ _ _ _ tag A t I ds δ ht lab Y _ _ B j b y left m ns Z _ _ B' k b' z right chg
      v₀ R₀ R c hd hj sp pos ne old gap gen placed top num wt lp count mass longest order all size
      Λ V _ _ support outside kind φ d hh l sizes lengths extra =>
    obtain ⟨M,hM,sep,small⟩ := separator h₂ pos ne gap
    obtain ⟨period,cover⟩ := placement v₀.resPrime.property hl pos placed
    have x := poly_bound h₁ hc.le hcg n
    have hpow : C ≤ (G:ℝ)^(n+2) := by
      have h := old_count h₁ hcg n
      exact (le_mul_of_one_le_right hc.le h₁).trans h
    have big : Real.log v₀.resPrime.val ≤ (G:ℝ)^(n+2) := by
      rw [pow_succ _ (n+1)]
      exact (lp.trans x).trans (le_mul_of_one_le_right (by positivity) h₁)
    exact bound ds δ ht lab left m ns right chg hd hj sp pos hM (pad_pos G).le
      old sep small gen cover top (num.trans (mul_le_mul_of_nonneg_right hcg gp.le))
      (fun r hr => (wt r hr).trans (mul_le_mul_of_nonneg_left hcg (rootSector t).mass_pos.le))
      period big (fun a => (count a).trans (old_count h₁ hcg n))
      (fun a r hr => (mass a r hr).trans (mul_le_mul_of_nonneg_left hpow (rootSector t).mass_pos.le))
      (fun a r hr => (add_le_add_left (longest a r hr) _).trans (upper_length hg hc.le hcg n))
      order all size support outside kind φ d hh l le_rfl gp.le
      (envelope_mono sizes (height_bound hcg s))
      (fun a r hr => (lower_length h₁ hc hcg s).trans (lengths a r hr))
      extra (pad_budget gp hl cutoff)

end
end Erdos366.UniformStep
