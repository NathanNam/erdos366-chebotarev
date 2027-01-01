import AW78Budget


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

variable {α U : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]

def toll (Γ : Ctx T P) (y : ∀ i, P i → U) (h : ℝ) :=
  (raise Γ h y).price - Γ.price

def normalized (B : ℕ) (O : Sector) (c : Asymptotic u) : ℝ :=
  Asymptotic.st c / (B * O.mass)

/-- Real normalization is applied only after proving boundedness on both sides. -/
theorem in_units {B : ℕ} {O : Sector} {c l : Asymptotic u} {h e w : ℝ}
    (hb : 0 < B) (h₀ : 0 ≤ c) (h₁ : c ≤ l)
    (h₂ : l ≤ Asymptotic.const u (h * (O.mass * (B * e * w)))) :
    Asymptotic.const u (Asymptotic.st c) = c ∧
    Asymptotic.const u (Asymptotic.st l) = l ∧
    0 ≤ normalized B O c ∧ normalized B O c ≤ normalized B O l ∧ normalized B O l ≤ h*e*w := by
  have a := Asymptotic.const_st_of_nonneg h₀ (h₁.trans h₂)
  have b := Asymptotic.const_st_of_nonneg (h₀.trans h₁) h₂
  have pos : 0 < (B : ℝ)*O.mass := mul_pos (by positivity) O.mass_pos
  refine ⟨a,b,div_nonneg ?_ pos.le,div_le_div_of_nonneg_right ?_ pos.le,(div_le_iff₀ pos).mpr ?_⟩
  · exact Asymptotic.const_nonneg.mp (a.symm ▸ h₀ : 0 ≤ Asymptotic.const u (Asymptotic.st c))
  · apply (Asymptotic.const_le (u := u)).mp
    rwa [a,b]
  · rw [show h*e*w*((B : ℝ)*O.mass) = h*(O.mass*(B*e*w)) by ring]
    apply (Asymptotic.const_le (u := u)).mp
    rwa [b]

/-- Units for the absolute error between two bounded prices. -/
theorem quote_gap {B : ℕ} {O : Sector} {c v : Asymptotic u} {E : ℝ}
    (hb : 0 < B) (hc : Asymptotic.const u (Asymptotic.st c) = c)
    (he : |c-v| ≤ Asymptotic.const u E) :
    Asymptotic.const u (Asymptotic.st v) = v ∧
    |normalized B O c - normalized B O v| ≤ E / (B * O.mass) := by
  obtain ⟨a,b⟩ := abs_le.mp he
  have l : Asymptotic.const u (Asymptotic.st c - E) ≤ v := by
    rw [map_sub,hc]
    exact sub_le_comm.mp b
  have r : v ≤ Asymptotic.const u (Asymptotic.st c + E) := by
    rw [map_add,hc,add_comm]
    exact sub_le_iff_le_add.mp (by rw [← neg_sub];exact neg_le.mp a)
  have hv := Asymptotic.const_st l r
  have z : |Asymptotic.st c - Asymptotic.st v| ≤ E := by
    have lo : Asymptotic.st c - E ≤ Asymptotic.st v := by
      apply (Asymptotic.const_le (u := u)).mp
      rwa [hv]
    have hi : Asymptotic.st v ≤ Asymptotic.st c + E := by
      apply (Asymptotic.const_le (u := u)).mp
      rwa [hv]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hv,?_⟩
  have pos : 0 < (B : ℝ)*O.mass := mul_pos (by positivity) O.mass_pos
  unfold normalized
  rw [← sub_div, abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right z pos.le

end
end Erdos366.RawPacket
