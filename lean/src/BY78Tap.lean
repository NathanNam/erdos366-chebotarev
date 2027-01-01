import Decay
import AW78Upper
import AV76Root
import AW78Term

namespace Erdos366.LiteralGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.RawPacket Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α U V : Type} {u : Ultrafilter α} {T : Series u} {Z : α → Type}
    [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]

/-- A menu containing just the literal tap charges precisely the body increment. -/
theorem full_price (Γ : Ctx T Z) (y : ∀ i, Z i → U) (h : ℝ) :
    Erdos366.Literal.charge (one_tap T Z h) Γ (fun _ => id) y = toll Γ y h := by
  simp only [one_tap,Erdos366.Literal.charge,toll,add_zero]

/-- Compare the finite tap and the literal tap without changing the installed context. -/
theorem reduce_price [Finite V] [AddCommGroup V] (Γ : Ctx T Z)
    (y : ∀ i, Z i → U) (ρ : U → V) (h : ℝ) :
    0 ≤ Erdos366.ReplaceGate.charge Γ (fun i z => ρ (y i z)) h ∧
    Erdos366.ReplaceGate.charge Γ (fun i z => ρ (y i z)) h ≤ toll Γ y h := by
  unfold Erdos366.ReplaceGate.charge
  rw [Ctx.inc_tap]
  exact image_bounds Γ h y (fun _ => ρ)

/-- Simultaneous raw saturation, in the order of the two charges.
The real normalization is used only for bounded classes. -/
def Compared (b : ℕ) (J : Sector) (z ε : ℝ) (q l : Asymptotic u) :=
  Asymptotic.const u (Asymptotic.st q) = q ∧
  Asymptotic.const u (Asymptotic.st l) = l ∧
  0 ≤ normalized b J q ∧ z - ε ≤ normalized b J q ∧
  normalized b J q ≤ normalized b J l ∧ normalized b J l ≤ z ∧
  |normalized b J q - z| ≤ ε ∧ |normalized b J l - z| ≤ ε

theorem sandwich {b : ℕ} {J : Sector} {h e w ε : ℝ} {q l : Asymptotic u}
    (hb : 0 < b) (hn : 0 ≤ q) (hle : q ≤ l)
    (lo : Asymptotic.const u ((b:ℝ)*J.mass*(h*e*w - ε)) ≤ q)
    (hi : l ≤ Asymptotic.const u (h * (J.mass * (b * e * w)))) :
    Compared b J (h*e*w) ε q l := by
  obtain ⟨eq,el,n,m,x⟩ := in_units hb hn hle hi
  have hp : 0 < (b:ℝ)*J.mass := mul_pos (by positivity) J.mass_pos
  have low : h*e*w - ε ≤ normalized b J q := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact Asymptotic.const_le.mp (lo.trans_eq eq.symm)
  exact ⟨eq,el,n,low,m,x, by rw [abs_of_nonpos (sub_nonpos.mpr (m.trans x))]; linarith,
    by rw [abs_of_nonpos (sub_nonpos.mpr x)]; linarith⟩

end
end Erdos366.LiteralGate
