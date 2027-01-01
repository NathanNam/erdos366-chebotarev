import BY78Tap
import BY78Mass
namespace Erdos366.LiteralGate
open Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open NumberField Module
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.SameGate
open Erdos366.DigitMotion (letters)
variable {β ι : Type} {G : ℕ}

/-- The log cardinalities sum once over the tree, even for unequal depths. -/
theorem price_sum {E : Type} [Field E] [NumberField E] {b : ℕ}
    {L : β → Set (Fin b → 𝓞 E)} {w g : ℝ} {t : Tree β Unit}
    (sep : Separate t) (pr : ∀ i, LogPrices E (share t i * w) g (L i)) :
    Erdos366.ShadowHeight.total (fun i => log (Nat.card ↥(L i))) t =
      (b:ℝ)*finrank ℚ E*w := by
  have r := sum_width sep (fun i => log (Nat.card ↥(L i))) ((b:ℝ)*finrank ℚ E*w)
    0 (fun i _ => by rw [(pr i).2.2.1]; ring)
  simpa only [mul_zero,add_zero] using r

variable {A : β → Type} [Fintype β] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y] [Nonempty Y]
    {V : Env Y} {I : Sector} {tag : β → Sector}
    {p : Path (background A tag) V}
    {t : Tree β Unit} {F : Unit → Law ι} {v : Y → Vec ι} {r : Design}
    {α : Type} {u : Ultrafilter α} {T : Series u}
    {k : ∀ i, Copy ((letters T tag A).A i) Y} {Δ : Ctx T (fun i => (k i).V)}

/-- The upper estimate is for the very same installed copy used in the
lower estimate. No choice of a new table or change of extension occurs. -/
theorem installed_upper {g : ∀ i, A i → Vec ι} {e w : ℝ} {n : ℕ}
    (hg : 4 ≤ log G) (ht : Ordered I t) (tagged : labels tag t)
    (win : Leaves (fun J _ => J.mass ≤ (rootSector t).mass) t)
    (total : Erdos366.ShadowHeight.total (fun i => log (Nat.card (A i))) t = (batch G:ℝ)*e*w)
    (la : Layout I (slack G) (cap t G) F r (ports g) t p v)
    (b : Same p (fun _ => id) (letters T tag A) k I (slack G) (cap t G) F r (ports g) t v)
    (inst : Estimate p (letters T tag A) k (ports g) t v (fun _ => 1)
      (cap t G) (slack G) (fun _ => id) Δ)
    (fit : Erdos366.Literal.Fits v n)
    {h : ℝ} (hh : 0 ≤ h) (top : h ≤ marker G) :
    toll Δ (fun i => v ∘ (k i).top) h ≤
      Asymptotic.const u (h * ((rootSector t).mass * (batch G * e * w))) := by
  have hs : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith)
  have hc : 0 ≤ cap t G := by unfold cap marker; positivity
  have hi : h ≤ 1 * cap t G := by
    rw [one_mul]
    exact top.trans (le_mul_of_one_le_left (hh.trans top)
      (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num)))
  obtain ⟨a,hg'⟩ := finite_bounds g
  have hx := tagged_inputs tagged g hg'
  obtain ⟨_,lc,hz,_⟩ := raw_floor T tag g t
  have cost := literal_bound la b inst.1 hs hc ht hx lc hz zero_le_one hh (fun _ => hi) fit
  rw [weighted_cost] at cost
  have bd := mass_budget g win
  rw [total] at bd
  exact cost.trans (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left bd hh))

end
end Erdos366.LiteralGate
