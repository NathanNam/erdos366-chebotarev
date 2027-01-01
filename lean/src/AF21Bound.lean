import AF21Difference

namespace Erdos366.Fibres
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
open Erdos366.Primary

variable {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E)

variable [Fintype β]

/-- A single constant valid for every initial embedding.
It also forces positive depth above the full range of shifts. -/
theorem common_bound (h : Separate A g pos) (ht : 0 ≤ t) :
    ∃ C : ℝ, t < C ∧ ∀ e : E →+* ℂ_[v.resPrime], Cancels A e g q t pos C := by
  choose c hc using fun e : E →+* ℂ_[v.resPrime] => one_embedding A e g q t pos h ht
  let C := ‖c‖ + t + 1
  have hC : t < C := by unfold C; linarith [norm_nonneg c]
  refine ⟨C,hC,?_⟩
  intro e P hP H hH r X
  have hle : c e ≤ C := by
    have he := norm_le_pi_norm c e
    rw [Real.norm_eq_abs] at he
    unfold C
    linarith [le_abs_self (c e)]
  have hge := ge_zero v.resPrime P
  exact (hc e).2 P hP H (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle
    (add_nonneg zero_le_one hge)) hH) X

theorem above_t {p' : Nat.Primes} {C t H : ℝ} {P : ℕ}
    (ht : 0 ≤ t) (hc : t < C) (h : High p' C P H) : t < H := by
  have hle := mul_nonneg (ht.trans hc.le) (ge_zero p' P)
  unfold High at h
  rw [mul_add,mul_one] at h
  exact hc.trans (lt_of_le_of_lt (le_add_of_nonneg_right hle) h)

end
end Erdos366.Fibres
