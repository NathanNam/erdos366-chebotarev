import Q18Single
import Q18Path

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Erdos366.Layer

variable {p : Nat.Primes} {E : Type} [Field E]
variable {J V : Type} [AddCommGroup V] [Module E V] [Fintype J] [DecidableEq J]

def increment (t : Slot p E) (x : E) : ℝ :=
  (p.val:ℝ)^(-t.1) * (-Real.log ‖t.2 x‖)

theorem increment_mul (t : Slot p E) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    increment t (x*y) = increment t x + increment t y := by
  unfold increment
  rw [map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hx))
    (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hy))]
  ring

theorem increment_pow (t : Slot p E) (x : E) (n : ℕ) :
    increment t (x^n) = (n:ℝ) * increment t x := by
  unfold increment
  rw [map_pow,norm_pow,Real.log_pow]
  ring

theorem filtered_total [Infinite E] (t : Slot p E) (q : J → ℕ) (W : (J → V) → ℝ)
    (step : ∀ (b c : J → V), Moves E q b c → ∀ (i : J) (d : J → E), d i ≠ 0 →
      (∀ j, q j < q i → d j = 0) → (∀ j, j ≠ i → c j = b j) →
      c i = ∑ j, d j • b j → W c = W b + (q i:ℝ) * increment t (d i))
    (b c : J → V) (h : Moves E q b c) :
    W c = W b + increment t (multDet E q b c) := by
  let R (a z : J → V) := Moves E q a z ∧ W z = W a + increment t (multDet E q a z)
  refine (walk q R ?_ ?_ ?_ b c h).2
  · intro a ha
    refine ⟨⟨ha,ha,fun _ => rfl⟩,?_⟩
    simp [multDet_self q a ha,increment]
  · rintro a y z ⟨hy,h₁⟩ ⟨hz,h₂⟩
    refine ⟨⟨hy.1,hz.2.1,fun l => (hy.2.2 l).trans (hz.2.2 l)⟩,?_⟩
    rw [multDet_comp q a y z hy hz,increment_mul t _ _ (multDet_ne q y z hz)
      (multDet_ne q a y hy),h₂,h₁]
    ring
  · rintro a z haz ⟨i,d,hd,hq,he,hi⟩
    refine ⟨haz,?_⟩
    rw [multDet_replace q a z haz i d hq he hi,increment_pow]
    exact step a z haz i d hd hq he hi

end
end Erdos366.Flag
