import C64Energy
import C64Sharp

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

/-- Finite unions of tiles on disjoint positive support. -/
inductive Steps (q : Nat.Primes) (X : ℝ) : (ℝ → ℝ) → Prop where
  | tile {b : Set ℝ} (hb : IsBand b) (z : Tilt q) (hz : z ≠ 0)
      (hle : nu q z ∈ Icc 0 X) : Steps q X (level b (nu q z))
  | join {f g} (hf : Steps q X f) (hg : Steps q X g)
      (hd : ∀ u, 0 < u → min (f u) (g u) = 0) : Steps q X (f ⊔ g)

end
end Erdos366.Cyclic
