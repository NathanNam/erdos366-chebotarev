import AE21Vector
import AD21End

namespace Erdos366.Primary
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

open Erdos366.Depth

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

omit [NumberField E] [IsGalois ℚ E] in
theorem select_row (hx : Function.Injective X) (ha : ∀ i, Outer X (D i))
    (i : β) (j : Fin m) :
    lifted X D (pos i) (X j) = unitRows E pos i j := by
  unfold lifted axis unitRows
  rw [Pi.add_apply,ha (pos i) j,add_zero]
  by_cases h : j = pos i
  · subst j; simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (show X j ≠ X (pos i) from fun he => h (hx he))]

omit [IsGalois ℚ E] in
theorem lifted_free (h : Separate A g pos) (hx : Function.Injective X)
    (ha : ∀ i, Outer X (D i)) :
    Free A (tag (v := v) e g) (fun i => lifted X D (pos i)) := by
  intro z hz w
  apply LinearIndependent.of_comp (LinearMap.funLeft E E X)
  have hi := unit_free A e g pos h z hz w
  refine Eq.mp ?_ hi
  congr 1
  funext i j
  exact congrArg (fun u : 𝓞 E => (u : E)) (select_row pos X D hx ha i.val j).symm

end
end Erdos366.Primary
