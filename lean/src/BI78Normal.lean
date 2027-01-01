import BI78Total

namespace Erdos366.VectorGate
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
open Erdos366.FreshGate (ambient)
variable {V : Type} [Fintype V] {F : V → Type} [∀ v, Field (F v)] [∀ v, Finite (F v)]
    {J : Sector} {n : V → ℕ} {S : Shape} {d h : ℝ}
    {t : ∀ v, Layout ambient J (n v)}
    {z : ∀ v, Input T (F v) J (n v)}

/-- In the units of Proposition 7.8. Supply the log count and a linear
lower bound on the lengths explicitly. -/
def Normalized (S : Shape) (d : ℝ) (z : ∀ v, Input T (F v) J (n v)) :=
  ∀ (h b e w a : ℝ), 0 ≤ h → 0 < b → 0 < a →
    size F n = b*e*w → (∀ v, a*b ≤ n v) →
    ∃ y : ℝ, (∀ l : List (Slot n), (∀ k, k ∈ l) →
      bill z l h = Asymptotic.const u (b*J.mass*y)) ∧
      charge (product z) (combinedAt z) h = Asymptotic.const u (b*J.mass*y) ∧
      h*e*w*(1-rate S d (a*b)) ≤ y ∧ y ≤ h*e*w

theorem normalized (a₀ : Bounds S d z) : Normalized S d z := by
  intro h b e w a hh hb ha eq len
  obtain ⟨y,l,r,lo,hi⟩ := a₀ h (a*b) hh (mul_pos ha hb) len
  rw [eq] at lo hi
  have p := mul_pos hb J.mass_pos
  refine ⟨y/(b*J.mass),?_⟩
  rw [mul_div_cancel₀ _ p.ne']
  refine ⟨l,r,(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · convert lo using 1
    ring
  · convert hi using 1
    ring

end
end Erdos366.VectorGate
