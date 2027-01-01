import BH79Plan
import BH79Scale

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

def reach (D : ℕ) := 2*((D:ℝ)+1)
def threshold (D : ℕ) := 1/(6400*(reach D)^2)

theorem reach_ge (D : ℕ) : 2 ≤ reach D := by
  unfold reach
  linarith [Nat.cast_nonneg (α := ℝ) D]

theorem threshold_pos (D : ℕ) : 0 < threshold D := by
  have k : 0 < reach D := by linarith [reach_ge D]
  unfold threshold
  positivity

theorem scales (D : ℕ) (hd : 0 < d) (hlim : d ≤ threshold D) :
    Scale (reach D) d := by
  have k : 0 < reach D := by linarith [reach_ge D]
  refine ⟨reach_ge D,hd,?_⟩
  unfold threshold at hlim
  have e := (le_div_iff₀ (by positivity : 0 < 6400*(reach D)^2)).mp hlim
  unfold slack
  linarith

theorem shape_room {A : Plan n} {S : Shape} (eq : shape A = S) :
    2*(depth A:ℝ) ≤ reach (levels S) := by
  rw [← eq,shape_depth]
  unfold reach
  linarith


end
end Erdos366.SiteGate
