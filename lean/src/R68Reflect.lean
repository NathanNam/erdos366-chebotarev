import R68Observation

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

theorem reflect (Z : ScaledModel v κ) (hn : n ≤ N) (hl : N ≤ L)
    (P : BProbe Z.series I (fun _ => ModO E (p^n)))
    (Q : BProbe Z.series I (fun _ => ModO E (p^N)))
    (he : P.raw.pull 0 (red Z E (hn.trans hl)) = Q.raw.pull 0 (red Z E hl)) :
    P.raw.pull 0 (red Z E hn) = Q.raw := by
  have hx : (P.pull (red Z E hn)).pull (red Z E hl) = P.pull (red Z E (hn.trans hl)) := by
    rw [BProbe.pull_pull]
    exact BProbe.pull_congr _ (Eventually.of_forall fun _ => lower_trans v.resPrime hn hl)
  rw [← BProbe.raw_pull,← BProbe.raw_pull,← hx] at he
  exact congrArg BProbe.raw ((BProbe.pull_inj _ (red_surj Z E hl)).mp (BProbe.raw_injective he))

theorem self (Z : ScaledModel v κ) (P : BProbe Z.series I (fun _ => ModO E (p^n))) :
    P.raw.pull 0 (red Z E (le_refl n)) = P.raw := by
  have hh : P.pull (red Z E (le_refl n)) = P := by
    have h : P.pull (red Z E (le_refl n)) = P.pull (fun _ => AddMonoidHom.id _) :=
      BProbe.pull_congr _ (Eventually.of_forall fun _ => lower_self v.resPrime n)
    rw [h]
    refine BProbe.eq_semantic fun Ω x hx => ?_
    rw [BProbe.has_pull,and_iff_right hx]
    rfl
  exact congrArg BProbe.raw hh

end
end Erdos366.Rho
