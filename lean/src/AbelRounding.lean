import AbelRules
import AbelSaw

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem unround {u : ℝ} (hu : 0 ≤ u) : (⌊u⌋₊ : ℝ) = u - saw (u+0) - 1/2 := by
  rw [natCast_floor_eq_intCast_floor hu,saw,add_zero,Int.fract]
  ring

def floorDiff (d : Pulse M) (x : ℝ) :=
  ((topN d x/M : ℕ):ℝ) - ((botN d x/M : ℕ):ℝ) - widthRate d*x

theorem floor_mean (hl : 2 < M) (d : Pulse M) : LogMean (floorDiff d) 0 := by
  obtain ⟨hb,hab,_⟩ := rate_bounds hl d
  have ha := hb.trans hab
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hi := (saw_mean_zero (div_pos hb hm) 0).sub (saw_mean_zero (div_pos ha hm) 0)
  rw [sub_zero] at hi
  refine hi.congr ?_
  intro x hx
  have hx' := zero_lt_one.trans_le hx
  rw [floorDiff,top_div,bot_div,unround (mul_pos (div_pos ha hm) hx').le,
    unround (mul_pos (div_pos hb hm) hx').le,width_eq]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms unround
#print axioms floorDiff
#print axioms floor_mean
