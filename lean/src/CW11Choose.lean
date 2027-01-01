import CW11Stages
import CW11Balance

namespace Erdos366.DigitLifts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
open NumberField Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.DigitPrice Erdos366.PacketFamily Erdos366.MarkerFee
open Erdos366.RegisterGate Erdos366.MarkerGate Erdos366.LeafScale Erdos366.SplitDigits
open Erdos366.RestoreGate Erdos366.LinearGate Erdos366.BatchGate

def unitCost (K : Type) [Field K] [NumberField K] := (balanced_divisors K).choose

theorem unitCost_ge (K : Type) [Field K] [NumberField K] : 1 ≤ unitCost K :=
  (balanced_divisors K).choose_spec.1

variable {E : Type} [Field E] [NumberField E] {β K : Type}
    {v : FinPlace E} {G : ℕ} {ξ M ε : ℝ} {R : List (Entry β E)}
    {c : β → ℝ} {m : β → Multiplier E}

/-- Keep the principal product of ideals. On an unused leaf take one. -/
theorem select_leaf (step : Step v ξ G R c ε M m) (l : β) :
    ∃ r : Multiplier E, Generates (over v) (used R l) r ∧
      (used R l = ∅ → r.value = 1) ∧
      ∀ σ : E →+* ℂ, ‖σ r.value‖ ≤ unitCost E * v.resPrime.val := by
  classical
  by_cases empty : used R l = ∅
  · refine ⟨⟨1,one_ne_zero⟩,?_,fun _ => rfl,?_⟩
    · simp [Generates,empty]
    · intro σ
      have hp : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.one_le
      have h : 1 ≤ unitCost E * v.resPrime.val := one_le_mul_of_one_le_of_one_le (unitCost_ge E) hp
      change ‖σ ((1 : 𝓞 E) : E)‖ ≤ _
      rw [RingOfIntegers.coe_eq_algebraMap,map_one,map_one,norm_one]
      exact h
  obtain ⟨u,hu⟩ := (balanced_divisors E).choose_spec.2 _ v.resPrime.property.pos _
    (prime_factor step l)
  refine ⟨⟨(u : 𝓞 E) * (m l).value, mul_ne_zero u.ne_zero (m l).ne⟩,?_,
    fun h => (empty h).elim,hu⟩
  exact (Ideal.span_singleton_mul_left_unit u.isUnit _).trans (step.2.2.2.2.2.1 l)

/-- Before choosing the new alphabets we may rechoose the generators.
The step place, bands, automorphisms, widths and all scale data are unchanged. -/
theorem choose_step (step : Step v ξ G R c ε M m) :
    ∃ r : β → Multiplier E, Step v ξ G R c ε M r ∧
      (∀ l, used R l = ∅ → (r l).value = 1) ∧
      Generators r (log (unitCost E * v.resPrime.val)) := by
  choose r gen one bound using select_leaf step
  refine ⟨r,⟨step.1,step.2.1,step.2.2.1,step.2.2.2.1,step.2.2.2.2.1,gen,
    step.2.2.2.2.2.2⟩,one,?_⟩
  intro l σ
  have pos : 0 < unitCost E * v.resPrime.val :=
    mul_pos (zero_lt_one.trans_le (unitCost_ge E)) (by exact_mod_cast v.resPrime.property.pos)
  rw [exp_log pos]
  exact bound l σ

/-- The hypothesis on generator size in Follows can be met by the
choice above if the logarithm of the rational prime grows moderately. -/
theorem polynomial_step (step : Step v ξ G R c ε M m) {n : ℕ}
    (hg : 2 ≤ (G:ℝ)) (fixed : log (unitCost E) ≤ (G:ℝ)^n)
    (logp : log v.resPrime.val ≤ (G:ℝ)^n) :
    ∃ r : β → Multiplier E, Step v ξ G R c ε M r ∧
      (∀ l, used R l = ∅ → (r l).value = 1) ∧
      Generators r ((G:ℝ)^(n+1)) ∧ log v.resPrime.val ≤ (G:ℝ)^(n+1) := by
  obtain ⟨r,st,one,gen⟩ := choose_step step
  have nonneg : 0 ≤ (G:ℝ)^n := by positivity
  have width : (G:ℝ)^n + (G:ℝ)^n ≤ (G:ℝ)^(n+1) := by
    rw [pow_succ, ← mul_two]
    exact mul_le_mul_of_nonneg_left hg nonneg
  refine ⟨r,st,one,?_,logp.trans ((le_add_of_nonneg_right nonneg).trans width)⟩
  intro l σ
  refine (gen l σ).trans (exp_le_exp.mpr ?_)
  rw [log_mul (zero_lt_one.trans_le (unitCost_ge E)).ne'
    (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)]
  exact (add_le_add fixed logp).trans width

/-- Every conjugate obeys the same simultaneous size bound. -/
theorem conjugate_size {A : ℝ} (h : Generators m A) (l : β) (g : Gal(E/ℚ)) (σ : E →+* ℂ) :
    ‖σ (g ((m l).value : E))‖ ≤ exp A :=
  h l (σ.comp g.toRingHom)

/-- The product over one complete coherent orbit, counted with multiplicity,
is the integer norm, including its sign. -/
theorem orbit_product [IsGalois ℚ E] (a : 𝓞 E) :
    ∏ g : Gal(E/ℚ), g (a : E) = (Algebra.norm ℤ a : E) := by
  rw [← Algebra.norm_eq_prod_automorphisms, ← Algebra.coe_norm_int, map_intCast]

end
end Erdos366.DigitLifts
