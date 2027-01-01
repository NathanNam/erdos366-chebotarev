import BE78Warm

namespace Erdos366.ForestGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion
variable {α β δ V : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I B C J : Sector} {v : V} {d : β → V → ℕ}
    {k : ℕ} {K D ε ρ h Z s : ℝ} {c : β → ℝ} {tag : β → Sector} {l r : Tree β δ}
    {R : α → Type} [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    {F : α → Type} [∀ i, Field (F i)] [∀ i, Finite (F i)]
    {t : ∀ i, R i} {q : ∀ i, R i →+* F i}
variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)] {Γ : Ctx T P}
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {Δ : Ctx T Q} {j : ∀ i, Q i → P i}
    {A : V → Type} {e : ∀ i, P i → ∀ b, Words A (d b)}
    {f : ∀ b, ℕ → ∀ i, Words A (d b) → R i}
    {z : ∀ i, P i → R i} {w : ℕ → ∀ i, P i → F i}
variable [Fintype β] [Fintype V] [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]

omit [Fintype β] in
theorem height_mono {b : β} (hs : 0 ≤ s) (hc : 0 < c b) (hk : 0 < K)
    {i j : β → ℕ} (le : i b ≤ j b) :
    temperatures c j s K D b ≤ temperatures c i s K D b := by
  apply add_le_add le_rfl
  apply max_le_max _ le_rfl
  unfold nominal
  exact div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr le) hk.le) hs)) hc.le

theorem tip_heat (ext : (warm T tag A d |s| s).Ext Γ e) (hs : 0 ≤ s)
    (hc : ∀ i, 0 < c i) (hk : 0 < K) (hu : K ≤ D)
    (hd : ∀ b u, (d b u:ℝ) ≤ D) (hlen : ∀ b, (d b v:ℝ) = c b*K)
    (one : localLift f v) (b : β) (i : ℕ) (n : β → ℕ) (le : i ≤ n b) :
    (canonical Γ).Has (Probe.tap (up (temperatures c n s K D b)) : Probe T (tag b) R)
      (port Γ (feedDigits f e b i)) := by
  have h : Lifts (fun b => f b i) v (fun _ => i) := fun b => one b i
  obtain ⟨ty,a⟩ := World.has_tap.mp (word_tap ext hs (hc b) hk hu hd (hlen b) h)
  exact World.has_tap.mpr ⟨ty,a.cool fun _ => by
    simpa only [temp_up] using height_mono (D := D) (i := fun _ => i) (j := n) hs (hc b) hk le⟩

end
end Erdos366.ForestGate
