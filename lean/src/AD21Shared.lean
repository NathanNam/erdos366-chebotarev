import AD21Coordinates

namespace Erdos366.Depth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {β : Type} {m : ℕ}
    (A : Family v.resPrime β) (e : E →+* ℂ_[v.resPrime])
    (g : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (L d P : ℕ) (b : ℝ) (U : List β) (H : ℝ)
local notation "p" => v.resPrime.val
open Erdos366.Scalar
variable (a : β → Fin m → 𝓞 E) (t : ℝ)

variable (pos : β → Fin m) {α : Type} [Fintype α] (x : Fin m → α)

local notation "X" => (fun _ : Z.ι => α → ModO E (p^L))
local notation "S" => (select x (ModO E (p^L)))
local notation "Jₓ" => Prefix.joined Z I e L d b H U (x ∘ pos) (fun _ => A)
  (fun _ => g) (fun _ => q) (fun i => [i])

omit [IsGalois ℚ E] in
theorem row_through (i : β) (J : Probe Z.series I (fun _ => ModO E (p^L))) :
    (J.pull (up b) (fun _ => rowO E (p^L) (unitRows E pos i))).pull (up b) (fun _ => S) =
      J.pull (up b) (fun _ => Prefix.read_coord (ModO E (p^L)) (x (pos i))) := by
  refine le_antisymm (Probe.le_iff.mpr fun _ y hy => ?_)
    (Probe.le_iff.mpr fun _ y hy => ?_)
  · obtain ⟨h₀,h⟩ := World.has_pull.mp hy
    refine World.has_pull.mpr ⟨h₀,World.has_pull.mpr ⟨h₀.post_tap (fun _ => S),?_⟩⟩
    exact h.congr (Eventually.of_forall fun j => funext fun w =>
      (unit_eval pos (p^L) i (S (y j w))).symm)
  · obtain ⟨h₀,h⟩ := World.has_pull.mp hy
    exact World.has_pull.mpr ⟨h₀,(World.has_pull.mp h).2.congr
      (Eventually.of_forall fun j => funext fun w => unit_eval pos (p^L) i (S (y j w)))⟩

theorem joined_select :
    (joint Z I A e g q L d b U H (unitRows E pos)).pull (up b) (fun _ => S) = Jₓ := by
  unfold joint rowRead Prefix.joined Scalar.jet
  induction U with
  | nil => simp only [List.foldr_nil,Probe.pull_tap]
  | cons i l ih =>
    rw [List.foldr_cons,List.foldr_cons,Probe.pull_sup,ih,row_through]
    simp only [List.foldr_cons,List.foldr_nil,Probe.pull_sup,Probe.pull_tap,
      sup_eq_right.mpr (Probe.tap_le_pull _ _ _),Function.comp_apply]

end
end Erdos366.Depth
