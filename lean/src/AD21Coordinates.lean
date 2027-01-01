import AD21Uniform
import AD21Projection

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

/-- An occurrence is a single piece of one coordinate profile. On each
coordinate, bands with the same automorphism must be disjoint. -/
def Separate : Prop :=
  ∀ i j, pos i = pos j → g i = g j → ∀ z, z ∈ A.active i → z ∈ A.active j → i = j

def unitRows (E : Type) [Field E] (pos : β → Fin m) (i : β) : Fin m → 𝓞 E :=
  Pi.single (pos i) 1

omit [IsGalois ℚ E] in
theorem unit_free (h : Separate A g pos) :
    Free A (tag (v := v) e g) (unitRows E pos) := by
  intro z _ w
  let D := {i // z ∈ A.active i ∧ tag (v := v) e g i = w}
  let F : D → Fin m := fun i => pos i.val
  have hf : Function.Injective F := by
    intro i j hij
    refine Subtype.ext (h i.val j.val hij ?_ z i.property.1 j.property.1)
    ext y
    exact e.injective (DFunLike.congr_fun (i.property.2.trans j.property.2.symm) y)
  have he : (fun (i : D) j => (unitRows E pos i.val j : E)) =
      (fun i : Fin m => Pi.single i (1 : E)) ∘ F := by
    funext i j
    by_cases h' : j = pos i.val
    · subst j; simp [unitRows,F]
    · simp [unitRows,F,Pi.single_eq_of_ne h']
  rw [he]
  exact (Pi.linearIndependent_single_one (Fin m) E).comp F hf

omit [IsGalois ℚ E] in
theorem unit_eval (n : ℕ) (i : β) (y : Fin m → ModO E n) :
    rowO E n (unitRows E pos i) y = y (pos i) := by
  change (∑ j, modO n (unitRows E pos i j) * y j) = _
  rw [Finset.sum_eq_single (pos i)]
  · simp [unitRows]
  · exact fun j _ h => by simp [unitRows,Pi.single_eq_of_ne h]
  · simp

end
end Erdos366.Depth
