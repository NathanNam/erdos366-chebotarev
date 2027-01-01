import BV78Finish
import AU76Ring
import AV76Price
namespace Erdos366.BillGate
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

open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate

variable {β α : Type} {u : Ultrafilter α} {T : Series u}
  {D e G : ℕ} {t : Tree β Unit} {s : ℝ}

/-- One budget for the joint increment. Only the difference of prices
is sent to the standard part, and only positive scales are divided out. -/
def Tally (D e G : ℕ) (t : Tree β Unit) (s : ℝ) (z : Asymptotic u) :=
  ∀ A : ℝ, Ready D e G A →
    |z| ≤ Erdos366.ShadowGate.budget u t G A (fun _ => s) ∧
    (0 < s → z = Asymptotic.const u (Asymptotic.st z) ∧
      |Asymptotic.st z / (s * (batch G:ℝ) * (rootSector t).mass)| ≤ (G:ℝ)^(-A))

theorem tally {ι : Type} [Fintype ι] {z : Asymptotic u} (he : 0 < e)
    (hb : 0 < batch G) (hd : depth t ≤ D)
    (hj : Centered (radius G) (rootSector t)) (hk : Fintype.card ι = batch G * e)
    (hs : 0 ≤ s)
    (h : |z| ≤ Erdos366.BaseChange.error u ι t (fun _ => s) (cap t G) (slack G)) :
    Tally D e G t s z := by
  intro A ha
  have bound := h.trans (uniform_error he ha hd hj hk (.of_forall fun _ => hs))
  refine ⟨bound, fun pos => ?_⟩
  have hm : 0 < (rootSector t).mass := by
    by_contra! hle
    have h0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 4 by norm_num) hle)
      (exp_pos (2*(log (G:ℝ))^4)).le
    exact (not_lt_of_ge h0) (lt_of_lt_of_le zero_lt_one (root_lower hj))
  unfold Erdos366.ShadowGate.budget at bound
  rw [Asymptotic.mk_const] at bound
  exact divide (by positivity : 0 < s * (batch G:ℝ) * (rootSector t).mass) bound

variable {P Q : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] {B : α → Type}
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]

/-- The left charge is defined using the old assignment only. A projected
probe schedule and an ordinary scalar tap menu each have a unique price. -/
def Rates (D e G : ℕ) (s : ℝ) (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i)
    (I : Sector) (m : Unit → ∀ i, B i →+ B i →+ B i)
    (z : β → ∀ i, P i → B i) (t : Tree β Unit) (v : ∀ i, Q i → B i) :=
  ∀ h : ℝ, 0 ≤ h → h ≤ s * marker G →
    (∀ q : Menu T P h, ∃ w : Asymptotic u,
      (∀ w', Quote Γ I m z t q w' ↔ w' = w) ∧
      Tally D e G t s (bill q Δ j v - w)) ∧
    (∀ q : Schedule T P B (rootSector t) h, ∃ w : Asymptotic u,
      (∀ w', ProjectedQuote Γ I m z t q w' ↔ w' = w) ∧
      Tally D e G t s (joint q Δ j v - w))

theorem height (t : Tree β Unit) {h : ℝ} (hs : 0 ≤ s)
    (hh : h ≤ s * marker G) : h * 3^depth t ≤ 3 * (s * cap t G) := by
  have n : 0 ≤ s * marker G := mul_nonneg hs (by unfold marker; positivity)
  calc
    _ ≤ s * marker G * 3^depth t := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ 3 * (s * marker G * 3^depth t) := by
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by unfold cap; ring

end
end Erdos366.BillGate
