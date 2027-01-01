import BJ78Layout
import BJ78Every

namespace Erdos366.BinaryGate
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
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}

open Erdos366.VectorGate
open Erdos366.FreshGate (ambient)
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {B C J : Sector} {d : ℝ}

/-- A single real value represents every complete reading. Its existence
also holds at the exhibited full alphabet and list. -/
def Result (T : Series u) (B C J : Sector) (F : Type) [Field F] [Fintype F]
    (n : ℕ) (d : ℝ) :=
  ∀ (h b e w a : ℝ), 0 ≤ h → 0 < b → 0 < a →
    ((2*n:ℕ):ℝ) * Real.log (Nat.card F) = b*e*w → a*b ≤ (2*n:ℕ) →
    ∃ y : ℝ, h*e*w*(1-rate forkShape d (a*b)) ≤ y ∧ y ≤ h*e*w ∧
      Every T B C J F n h (b*J.mass*(h*e*w*(1-rate forkShape d (a*b)))) (b*J.mass*y) ∧
      exampleRequest T B C J F n h 0 (Asymptotic.const u (b*J.mass*y))

theorem gate_bound (v : Joint T forkShape d J) (p : Placed d B C J) (hn : 0 < n)
    {z : Input T F J (2*n)}
    (j : Joined ambient (atom T F B n) (atom T F C n) z) :
    Result T B C J F n d := by
  have r := realized p j
  have a := (v Unit (fun _ => F) (fun _ => 2*n)
    (fun _ => by exact Nat.mul_pos (by decide) hn) (fun _ => by
      change 2 ∣ 2*n
      exact dvd_mul_right _ _)).2 (singlePlace z) r
  intro h b e w c hh hb hc eq len
  obtain ⟨y,_,x,lo,hi⟩ :=
    a.2.1 h b e w c hh hb hc (by simpa [size] using eq) (fun _ => len)
  have u₀ : Every T B C J F n h (b*J.mass*(h*e*w*(1-rate forkShape d (c*b)))) (b*J.mass*y) := every_of_join p.1 j ((single_charge z h).symm.trans x)
    (mul_le_mul_of_nonneg_left lo (mul_pos hb J.mass_pos).le)
  exact ⟨y,lo,hi,u₀,attained u₀⟩

end
end Erdos366.BinaryGate
