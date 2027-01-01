import U68DefectCost
import U68Bound

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic Erdos366.Rho
open Erdos366.Sep Erdos366.Tile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (I : Sector)
variable {D : Type} [Finite D] [Nonempty D] {t : ℝ}
local notation "p" => v.resPrime.val

/-- The two costs in the recovery argument for a single lift and a
comparable pair of probes. The groups may vary with the series index. -/
theorem probe_bounds {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P Q : Probe Z.series I X) (w : ∀ i, D → X i)
    (hPQ : Q ≤ P) (hQ : Probe.tap 0 ≤ Q) :
    (Q.read w : Read Z.series (fun _ => Env.atom I D)).UB ⊥ (Q.cap 0) ∧
    (P.read w : Read Z.series (fun _ => Env.atom I D)).UB (Q.read w) (P.cap 0 - Q.cap 0) := by
  have hw : ∀ᶠ i in Z.U, (Env.atom I D).Typed I (w i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hu := Probe.read_ub_bot hw Q
  have hd := Probe.read_ub hw P Q
  rw [Probe.defect_tap_right hQ] at hu
  rw [Probe.defect_of_ge hPQ,← Probe.cap_zero,← Probe.cap_zero Q] at hd
  exact ⟨hu,hd⟩

end
end Erdos366.Product
