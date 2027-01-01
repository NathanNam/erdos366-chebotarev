import AN76Bound
import AN76Held

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open Finset

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (x : X → ι → ℤ) {r : ℕ} {S Y H : ℝ}

/-- Spectral 9220–9242, the extra tap recording the vector carry.
The type and floor tap for the carry are derived from the old value and the fresh part.
The unused residue vector remains in the assignment space. -/
theorem carry_cost (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) (hH : 0 ≤ H)
    {L : PriceModel} {I J : Sector} {A : Env (X × Fresh ι r)} {b : Body L (X × Fresh ι r)}
    (hb : b.Sep) (hj : J ≤ I)
    (ht : A.Typed I (old x r)) (hw : A.Typed J witness)
    (hx0 : b + Body.tap L 0 (old x r) ≤ b) (hy0 : b + Body.tap L 0 witness ≤ b) :
    let δ := (b + Body.tap L (up H) (vector r x)).cost A - b.cost A
    0 ≤ δ ∧ δ ≤ I.mass * H * ((Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S))) ∧
      δ ≤ H * ((Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S))) := by
  dsimp only
  obtain ⟨hlo,hhi⟩ := entropy_taps (vector r x) hb (typed x hj ht hw)
    (singleton_nonempty 0) (held x 0 hx0 hy0) {up H}
  rw [Body.taps_singleton] at hlo
  rw [Body.taps_singleton,width I hH] at hhi
  have hc := hhi.trans (mul_le_mul_of_nonneg_left (carry_entropy x hS hm hx)
    (mul_nonneg I.mass_pos.le hH))
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hs := h2.trans hS
  exact ⟨hlo,hc,hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hH I.mass_le_one) (by positivity))⟩

end
end Erdos366.Carry
