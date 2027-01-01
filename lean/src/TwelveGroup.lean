import CostOrbitRows

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}

theorem seven_sum {x y : E} (hn : Nonrational x y) (p : Nat.Primes) :
    let d := detValue x y
    partAt 7 x y p = 6*heightAt x y p -
      placeMean p (d (1,-3) * d (2,1) * d (3,-2) * (d (1,2) * d (2,-3) * d (3,-1))) := by
  let d := detValue x y
  have he : shortLines.filter (fun r => lineForm r = 7) =
      {(1,-3),(2,1),(3,-2),(1,2),(2,-3),(3,-1)} := by decide +kernel
  have h1 : d (1,-3) ≠ 0 := detValue_ne hn (by decide +kernel)
  have h2 : d (2,1) ≠ 0 := detValue_ne hn (by decide +kernel)
  have h3 : d (3,-2) ≠ 0 := detValue_ne hn (by decide +kernel)
  have h4 : d (1,2) ≠ 0 := detValue_ne hn (by decide +kernel)
  have h5 : d (2,-3) ≠ 0 := detValue_ne hn (by decide +kernel)
  have h6 : d (3,-1) ≠ 0 := detValue_ne hn (by decide +kernel)
  dsimp only
  rw [cost_short_total p x y,he,sum_insert (by decide +kernel),sum_insert (by decide +kernel),
    sum_insert (by decide +kernel),sum_insert (by decide +kernel),sum_insert (by decide +kernel),
    sum_singleton,placeMean_mul p (mul_ne_zero (mul_ne_zero h1 h2) h3)
      (mul_ne_zero (mul_ne_zero h4 h5) h6),placeMean_mul p (mul_ne_zero h1 h2) h3,
    placeMean_mul p (mul_ne_zero h4 h5) h6,placeMean_mul p h1 h2,placeMean_mul p h4 h5]
  unfold d
  ring

theorem seven_place (hz : Z^2+Z+1=0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (p : Nat.Primes) :
    partAt 7 (1-u) (Z-Z^2*u) p = 6*heightAt (1-u) (Z-Z^2*u) p -
      placeMean p (sevenForm (u^3)) := by
  have h := seven_sum hn p
  dsimp only [detValue] at h
  have e := seven_product hz u
  dsimp only [sevenDet] at e
  rw [e,placeMean_neg] at h
  exact h

end
end Global366.Twelve
open Global366.Twelve
#print axioms seven_sum
#print axioms seven_place
