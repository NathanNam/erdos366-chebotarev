import AY78Point


namespace Erdos366.SharedEval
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
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection

variable {α β V : Type} {u : Ultrafilter α} {T : Series u}
    [Fintype β] [Fintype V] {A : β → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {k : V → Type} [∀ v, Fintype (k v)] [∀ v, Nonempty (k v)]
    {tag : β → Sector} {d : β → V → ℕ}
variable {ι : Type} {g : ∀ n, A n → Vec ι}
    {readout : ∀ n, Vec ι → Words k (d n)}
variable {t : ℝ} [Fintype ι]
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {δ : Type} {I : Sector} {r : Tree β δ}
    {m : δ → ∀ i, G i →+ G i →+ G i}
variable {φ : ∀ i, Vec ι →+ G i}
variable {κ : Type} {F : κ → α → Type}
    [∀ j i, Finite (F j i)] [∀ j i, AddCommGroup (F j i)]
    {π : ∀ j i, G i →+ F j i} {q : List κ}
    {a b c : κ → ℝ} {h₀ h₁ hm : ℝ}
    {ha : ∀ j, a j ≤ h₀} {hb : ∀ j, b j ≤ h₁} {hc : ∀ j, c j ≤ hm}
    {p₀ p₁ pm : Asymptotic u}

variable {s : κ → ℝ} {h Z : ℝ} {code : Codes g d readout} {hs : ∀ j, s j ≤ 1}

theorem point_mid (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {hz : 0 ≤ Z} {hz' : 0 ≤ 2*Z}
    (a₀ : Point T tag code I m φ r π q h s hs 0 le_rfl p₀)
    (am : Point T tag code I m φ r π q h s hs Z hz pm)
    (a₁ : Point T tag code I m φ r π q h s hs (2*Z) hz' p₁) :
    pm ≤ (1/2:ℝ) • p₀ + (1/2:ℝ) • p₁ := by
  have e : Z = (1-1/2)*0+1/2*(2*Z) := by ring
  have v := moving_bound code hl ho hd (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (abs_of_nonneg (le_refl (0:ℝ))).le (abs_of_nonneg hz').le (abs_of_nonneg hz).le e e
    (fun j _ => by unfold pitch; ring) a₀ a₁ am
  rwa [show (1:ℝ)-1/2=1/2 by norm_num] at v

theorem product_secant (hl : labels tag r) (ho : Ordered I r)
    {co : α → ℝ} (hd : Tendsto co (u : Filter α) atTop) {hz : 0 ≤ Z} {hz' : 0 ≤ 2*Z}
    (a₀ : Point T tag code I m φ r π q h s hs 0 le_rfl p₀)
    (am : Point T tag code I m φ r π q h s hs Z hz pm)
    (a₁ : Point T tag code I m φ r π q h s hs (2*Z) hz' p₁)
    {a b c : ℝ} (ea : p₀ ≤ Asymptotic.const u a)
    (eb : Asymptotic.const u b ≤ pm) (ec : p₁ ≤ Asymptotic.const u c) :
    2*b ≤ a+c := by
  have v := point_mid hl ho hd a₀ am a₁
  have bnd := (eb.trans v).trans (add_le_add (smul_le_smul_of_nonneg_left ea
    (show (0:ℝ) ≤ 1/2 by norm_num)) (smul_le_smul_of_nonneg_left ec
    (show (0:ℝ) ≤ 1/2 by norm_num)))
  rw [← Asymptotic.const_mul,← Asymptotic.const_mul,← map_add,Asymptotic.const_le] at bnd
  linarith

end
end Erdos366.SharedEval
