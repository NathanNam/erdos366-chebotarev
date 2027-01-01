import BH79Root

namespace Erdos366.SiteGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

open NumberField OAI.NumberTheory.Transcendence.Arith WindowPrice
open scoped Topology

def offset (G : ℝ) := Real.exp (-((Real.log G)^4))

theorem eventually_small (D : ℕ) :
    ∀ᶠ G : ℝ in atTop, 0 < offset G ∧ offset G ≤ threshold D := by
  have hp : Tendsto (fun G : ℝ => (Real.log G)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  have z : Tendsto offset atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)
  filter_upwards [z.eventually (gt_mem_nhds (threshold_pos D))] with G h
  exact ⟨Real.exp_pos _,le_of_lt h⟩

theorem at_zero {K : Type} [Field K] [NumberField K]
    (P : WindowPrice.System K) {v : FinPlace K} (Z : ScaledModel v 0)
    (hz : Z.testPrice.SameTaps P.C) (S : Shape)
    (hd : 0 < d) (he : d ≤ threshold (levels S)) (kn : 0 < n) (hn : 2^levels S ∣ n) :
    Convolution Z.series S d (strip 0 (d^2/2) (by positivity)) n :=
  convolution_bound (covered P Z hz) (Z.tendsto_b.comp Z.tendsto_fst)
    S (scales _ hd he) kn hn

/-- Spectral 7.9, including the specified offset and every admissible
length. The estimate is for actual zero-scale taps. -/
theorem one_system (K : Type) [Field K] [NumberField K] :
    ∃ P : WindowPrice.System K, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∀ S : Shape, 0 < threshold (levels S) ∧
      0 < constant (reach (levels S)) (levels S) ∧
      ∀ᶠ G : ℝ in atTop, ∀ (v : FinPlace K) (Z : ScaledModel v 0),
        Z.testPrice.SameTaps P.C →
        ∀ n : ℕ, 0 < n → 2^levels S ∣ n →
        Convolution Z.series S (offset G)
          (strip 0 ((offset G)^2/2) (by unfold offset; positivity)) n := by
  obtain ⟨P⟩ := supply K
  refine ⟨P,agreement P,fun S => ⟨threshold_pos _,?_,?_⟩⟩
  · unfold constant coefficient
    positivity
  · filter_upwards [eventually_small (levels S)] with G e
    intro v Z eq n kn hn
    exact at_zero P Z eq S e.1 e.2 kn hn


end
end Erdos366.SiteGate
