import S14Sum

namespace Erdos366.Sep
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

open Erdos366.Rho
variable {α' β' : Type*}

theorem scaled_ae {P : ℝ → Prop} {q : ℝ} (hq : 0<q) (h : ∀ᵐ x ∂logHaar, P x) :
    ∀ᵐ x ∂logHaar, P (q*x) :=
  (logHaar_mul hq).quasiMeasurePreserving.ae h

theorem overlap (q : ℝ) (hq : 1 < q) (d : ℕ) (b : Set ℝ) (hb : SimpleBand (q^d) b)
    (T : Finset β') (f : β' → ℝ → ℝ)
    (hs : ∀ j ∈ T, ∀ᵐ x ∂logHaar, x ∉ b → f j x = 0) :
    ∀ᵐ z ∂logHaar, ∀ i j : ℤ, i ≠ j → (d:ℤ) ∣ j-i →
      (∀ y ∈ T, f y (q^i*z) = 0) ∨ (∀ y ∈ T, f y (q^j*z) = 0) := by
  have hp := zero_lt_one.trans hq
  have hs' : ∀ᵐ x ∂logHaar, ∀ j ∈ T, x ∉ b → f j x = 0 :=
    (Filter.eventually_all_finset T).mpr hs
  have HE : ∀ᵐ z ∂logHaar, ∀ i : ℤ, ∀ j ∈ T, q^i*z ∉ b → f j (q^i*z) = 0 :=
    ae_all_iff.mpr fun i => scaled_ae (zpow_pos hp i) hs'
  have HJ : ∀ᵐ z ∂logHaar, ∀ i : ℤ, ∀ a c : ℤ, (q^d)^a*(q^i*z) ∈ b →
      (q^d)^c*(q^i*z) ∈ b → a = c :=
    ae_all_iff.mpr fun i => scaled_ae (zpow_pos hp i) hb
  filter_upwards [HE,HJ] with z he hj
  intro i j hne hd
  by_cases hi : q^i*z ∈ b
  · right
    refine fun y hy => he j y hy ?_
    intro h
    obtain ⟨k,hk⟩ := hd
    have hz : (q^d)^k * (q^i*z) ∈ b := by
      rw [← zpow_natCast,← zpow_mul,← hk,← mul_assoc,← zpow_add₀ hp.ne',sub_add_cancel]
      exact h
    have heq := hj i 0 k (by rwa [zpow_zero,one_mul]) hz
    rw [← heq,mul_zero] at hk
    exact hne (sub_eq_zero.mp hk).symm
  exact Or.inl fun y hy => he i y hy hi

end
end Erdos366.Sep
