import BW78Finish
import BO78Finish
namespace Erdos366.AlignGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 6600
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate Erdos366.JointGate
open Erdos366.SameGate Erdos366.ShadowAngles
open Erdos366.FreshGate (strip)
open Erdos366.QuotientTerm (depth)
open Erdos366.ShadowAngles (ambient)
variable {β γ ρ V : Type} {δ : ℝ}

/-- This shape is fixed before the choice of G, the sectors and the digit lengths. -/
def outline : Tree β Unit → Shape
  | .leaf .. => .tip
  | .node _ _ l r => .branch (outline l) (outline r)

theorem height (t : Tree β Unit) : levels (outline t) = depth t := by
  induction t with
  | leaf => rfl
  | node J x l r il ir => simp only [outline,levels,Erdos366.QuotientTerm.depth,il,ir]

theorem same_shape {t r : Tree β Unit} (m : Matches δ t r) : outline r = outline t := by
  induction t generalizing r with
  | leaf => cases r with
    | leaf => rfl
    | node => contradiction
  | node _ _ _ _ il ir => cases r with
    | leaf => contradiction
    | node => exact congrArg₂ Shape.branch (il m.2.2.1) (ir m.2.2.2)

/-- The two statements of the angular rule use opposite summand orders. -/
theorem turn_child {J K : Sector} {z : ℝ} (h : Child δ z J K) :
    Spin (pivot J) z (halfWidth δ) K := by
  constructor
  · rw [pivot_eq,add_comm (Real.arctan J.hi)]
    exact h.1
  · rw [pivot_eq,add_comm (Real.arctan J.hi)]
    exact h.2

theorem centred_strip {J : Sector} {G : ℕ}
    (h : Centered (Erdos366.ShadowGate.radius G) J) :
    J = strip 0 ((offset G)^2/2) (by unfold offset; positivity) := by
  cases J with
  | mk l r lt =>
    obtain ⟨hl,hr⟩ := h
    change l = -((offset G)^2/2) at hl
    change r = (offset G)^2/2 at hr
    subst l r
    unfold strip
    simp only [zero_add,zero_sub]

end
end Erdos366.AlignGate
