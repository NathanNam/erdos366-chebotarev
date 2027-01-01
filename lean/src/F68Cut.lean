import S14Single

namespace Erdos366.Frob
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable [IsGalois ℚ E] {s t : ℤ} {g' h : Fontaine.Branch v.resPrime E}

/-- The contact is attained, with no rounding at the endpoint. -/
theorem contact_value (hne : (s,g') ≠ (t,h)) :
    ∃ z : Tilt v.resPrime, z ≠ 0 ∧ nu v.resPrime z = contact s g' t h := by
  obtain ⟨b,hb,_,_,he⟩ := cut_lift (actual t h) (actual s g').ξ
  have heq := bracket_reduction v.resPrime b hb
  refine ⟨reduction _ b,?_,?_⟩
  · intro hz
    rw [← heq,hz,bracket_zero,map_zero,map_zero] at he
    exact Jets.distinct hne he.symm
  · have hu := cut_log t h (reduction v.resPrime b)
    rw [cutoff,heq,he] at hu
    rw [contact,hu,mul_comm, mul_div_cancel_right₀ _ (scale_pos _ _).ne']

theorem cutoff_value (hne : (s,g') ≠ (t,h)) (a L m : ℕ) :
    ∃ z : Tilt v.resPrime, z ≠ 0 ∧ nu v.resPrime z =
      min (ceiling v.resPrime L m) ((a:ℝ) * contact s g' t h) := by
  obtain ⟨z,hz,he⟩ := contact_value (v := v) hne
  rcases le_total (ceiling v.resPrime L m) ((a:ℝ) * contact s g' t h) with h₁|h₁
  · obtain ⟨v',hv',_,ht⟩ := top_value (L := L) (m := m) v.resPrime
      (show 1 ≤ p^(m-L) from pow_pos v.resPrime.prop.pos _)
    rw [min_eq_left h₁]
    refine ⟨_,hv',?_⟩
    rw [ht,top,ceiling,Nat.cast_pow,min_self]
  · rw [min_eq_right h₁]
    exact ⟨_,pow_ne_zero a hz,by rw [grid_power,he]⟩

end
end Erdos366.Frob
