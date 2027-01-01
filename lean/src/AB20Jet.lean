import AB20Labels
import AB20Floor
import AB20Naturality

namespace Erdos366.Scalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
/-- The literal order-profile jet, on one scalar input modulo p^L. -/
def jet :=
  U.foldr (fun j R => R ⊔ arithmetic Z I e (g j) b (q j) L d
    (Cells.depth (A.active j) H)) (Probe.tap (up b))

theorem jet_floor : Probe.tap (up b) ≤ jet Z I A e g q L d b U H := by
  unfold jet
  induction U with
  | nil => exact le_rfl
  | cons i t ih => exact ih.trans le_sup_left

theorem change_one :
    rowRead Z I L d e g q (ones E β) b (fun j => Cells.depth (A.active j) H) U =
      (jet Z I A e g q L d b U H).pull (up b)
        (fun _ => rowO E (p^L) (fun _ : Fin 1 => 1)) := by
  unfold jet rowRead ones
  induction U with
  | nil => exact (Probe.pull_tap _ _).symm
  | cons i t ih => rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih]

omit [IsGalois ℚ E] in
theorem row_onto :
    Function.Surjective (rowO E (p^L) (fun _ : Fin 1 => 1)) := by
  intro y
  exact ⟨fun _ => y,by simp [rowO]⟩

theorem gain_jet (hκ : 0 < κ) (M : Matrix (Fin 1) (Fin 1) (𝓞 E)) :
    actual Z I L d A e g q (ones E β) P M b U 0 H =
      ((jet Z I A e g q L d b U H).pull (up b)
        (times (fun _ => ModO E (p^L)) P)).cap (up b) := by
  unfold Cells.actual sectorGain
  dsimp only [Pi.zero_apply]
  rw [no_flag Z I L d b hκ,change_one,sup_eq_right.mpr (Probe.tap_le_pull _ _ _)]
  have hz : (Probe.tap (up b) : Probe Z.series I
      (fun _ => Fin 1 → ModO E (p^L))).cap (up b) = 0 := sub_self _
  rw [hz,sub_zero]
  exact times_cap _ _ _ _ (Eventually.of_forall fun _ => row_onto L)

end
end Erdos366.Scalar
