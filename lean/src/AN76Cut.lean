import AN76End
import AN76Chain

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open Finset

/-- Scalar choice for the defect estimate in Spectral 9211–9219.
The geometric mask bound itself is separate. -/
theorem slope (r : ℕ) {H S : ℝ} (hH : 0 ≤ H) (hS : 1 ≤ S) :
    ∃ t : ℝ, 0 < t ∧ ∀ k : ℕ,
    k * Real.log (modulus r) * (H^2 / (4*t)) ≤ k * H * S * Real.exp (-S) := by
  let u := Real.exp (-S)
  have hp : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hu : 0 < u := Real.exp_pos _
  let t := 1 + max 0 (Real.log (modulus r) * H / (4*S*u))
  have ht : 0 < t := by unfold t; positivity
  have h : Real.log (modulus r) * H ≤ t * (4*S*u) :=
    (div_le_iff₀ (by positivity)).mp
      ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨t,ht,fun k => ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 4*t)]
  change _ ≤ (k:ℝ) * H * S * u * (4*t)
  calc
    _ = (k:ℝ)*H*(Real.log (modulus r)*H) := by ring
    _ ≤ (k:ℝ)*H*(t*(4*S*u)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem budget (k : ℕ) {H S : ℝ} (hH : 0 ≤ H) (hS : 1 ≤ S) :
    H * ((k:ℝ) * ((1+S+Real.log 2)*Real.exp (-S))) ≤ 3*k*H*S*Real.exp (-S) := by
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hh : 1+S+Real.log 2 ≤ 3*S := by linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) (Nat.cast_nonneg k)) hH).trans_eq
    (by ring)

/-- One odd modulus and one finite positive slope, before the assignment space,
old value, model and readings. The carry estimate uses only the two floor taps.
No claim of constructing the splice or paying for its mask is made here. -/
theorem cut_parameters {H S Y : ℝ} (hH : 0 ≤ H) (hS : 1 ≤ S) (hY : 0 ≤ Y) :
    ∃ r : ℕ, Real.exp (Y+S) ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2 * Real.exp (Y+S) ∧
    ∃ t : ℝ, 0 < t ∧
    (∀ k : ℕ, k * Real.log (modulus r) * (H^2 / (4*t)) ≤ k*H*S*Real.exp (-S)) ∧
    (∀ y : ZMod (modulus r), ((center y).natAbs : ℝ) ≤ Real.exp (Y+S)) ∧
    ∀ {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
      (x : X → ι → ℤ), (∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) →
    (∀ w : X × Fresh ι r, ∀ i,
      x w.1 i - center (w.2.1 i) =
        center (r := r) ((x w.1 i : ZMod (modulus r)) - w.2.1 i) + vector r x w i) ∧
    (entropy (vector r x) ≤ ∑ i, entropy (fun w => vector r x w i)) ∧
    ((∑ i, entropy (fun w => vector r x w i)) ≤
      (Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S))) ∧
    ∀ {L : PriceModel} {I J : Sector} {A : Env (X × Fresh ι r)} {b : Body L (X × Fresh ι r)},
      b.Sep → J ≤ I → A.Typed I (old x r) → A.Typed J witness →
      b + Body.tap L 0 (old x r) ≤ b → b + Body.tap L 0 witness ≤ b →
      let δ := (b + Body.tap L (up H) (vector r x)).cost A - b.cost A
      0 ≤ δ ∧ δ ≤ 3*(Fintype.card ι : ℝ)*H*S*Real.exp (-S) := by
  have h2 : Real.log 2 ≤ S := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨r,hr,hr'⟩ := odd_modulus hY h2
  obtain ⟨t,ht,hu⟩ := slope r hH hS
  refine ⟨r,hr,hr',t,ht,hu,lift_bound hr',?_⟩
  intro ι X _ _ _ _ x hx
  obtain ⟨hc,he⟩ := entropy_chain x h2 hr hx
  refine ⟨fun w i => decompose _ _,hc,he,?_⟩
  intro L I J A b hb hj hx' hw' hx0 hy0
  obtain ⟨hlo,_,hhi⟩ := carry_cost x h2 hr hx hH hb hj hx' hw' hx0 hy0
  exact ⟨hlo,hhi.trans (budget _ hH hS)⟩

end
end Erdos366.Carry
