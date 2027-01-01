import AW78Width
import AW78Scale


namespace Erdos366.RawPacket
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

variable {α β V P ι : Type} [Fintype V] [Fintype P] [DecidableEq P]
    {A : β → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {g : ∀ i, A i → Vec ι} {d : β → V → ℕ} {readout : ∀ i, Vec ι → Words k (d i)}
    {a : ℝ} {t : Tree β Unit} {B D e : ℕ} {s : P} {p m : P → ℕ} {loc : V → P}
    {ram f : V → ℕ}

/-- The total unscaled leaf bill in the units of the reference sector. -/
theorem packet_budget (ha : 0 < a) (hb : a < 1)
    (hi : Centered a (rootSector t)) (hj : Leaves (fun J _ => Window a J) t)
    (hc : Codes g d readout) (parts : halves d t (localLength B D s loc ram m))
    (hB : 0 < B) (hp : ∀ i, 0 < p i)
    (degree : ∀ i, ∑ v with loc v = i, ram v * f v = e)
    (unram : ∀ v, loc v = s → ram v = 1)
    (hk : ∀ v, Fintype.card (k v) = p (loc v) ^ f v) :
    weightSum (ports g) t ≤ (rootSector t).mass * (B * (e : ℝ) * width B D s p m) := by
  have b := upper_budget ha hb hi hj hc
  rw [dyadic_total parts, width_count hB hp degree unram hk] at b
  exact b

variable {u : Ultrafilter α} {T : Series u} {Z : α → Type} [∀ i, Finite (Z i)]
    [∀ i, Nonempty (Z i)] {Δ : Ctx T Z} {y : ∀ i, Z i → Vec ι}

/-- The exact constant conclusion also records the boundedness required to
use the real part of an asymptotic cost. -/
def Upper (B : ℕ) (O : Sector) (e w : ℝ) (Δ : Ctx T Z) (y : ∀ i, Z i → Vec ι) (h : ℝ) :=
  ∀ {U : Type} (ρ : ∀ _ : α, Vec ι → U),
    let c := toll Δ (fun i => ρ i ∘ y i) h
    let l := toll Δ y h
    Asymptotic.const u (Asymptotic.st c) = c ∧ Asymptotic.const u (Asymptotic.st l) = l ∧
    0 ≤ normalized B O c ∧ normalized B O c ≤ normalized B O l ∧ normalized B O l ≤ h*e*w

theorem scale_upper {h z e w : ℝ} {O : Sector} (hb : 0 < B) (hh : 0 ≤ h)
    (hz : z ≤ O.mass * (B * e * w))
    (hl : toll Δ y h ≤ Asymptotic.const u (h*z)) : Upper B O e w Δ y h := by
  intro U ρ
  have x := hl.trans (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hz hh))
  have p := image_bounds Δ h y ρ
  exact in_units hb p.1 p.2 x

end
end Erdos366.RawPacket
