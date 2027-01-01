import SK175Selected
import OAI.NumberTheory.Beal.WindowPrice.Mix

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

variable {C D : Type} [Fintype C] [Fintype D]

/-- Every literal is held fixed. Only the top of each tap changes. -/
theorem extensionMix187 (r : Readings E C G) (M : Matrix D C (𝓞 E))
    (u v : D → ℝ) (s : ℝ) :
    Test.Mix (1-s) s (extension r M u) (extension r M v)
      (extension r M (fun j => (1-s)*u j + s*v j)) := by
  unfold extension
  refine Test.Mix.sum fun a _ => Test.Mix.sum fun b _ => Test.Mix.sum fun j _ => ?_
  exact Test.Mix.run (le_of_eq (by ring))

/-- Mixing extensions over one and the same base gives convexity of the
normalized increments, without a sign assumption on the two heights. -/
theorem incrementMix187 (r : Readings E C G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (M : Matrix D C (𝓞 E)) (u v : D → ℝ)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    increment r sys pr l M (fun j => (1-s)*u j + s*v j) ≤
      (1-s)*increment r sys pr l M u + s*increment r sys pr l M v := by
  have hc := sys.C_transfer.mix hs
    ((Test.Mix.refl (base r pr l) s).add (extensionMix187 r M u v s))
  have hn : 0 < (r.A:ℝ) * batch G * r.out.mass :=
    mul_pos (mul_pos (Nat.cast_pos.mpr r.many) (batch_pos G)) r.out.mass_pos
  simp only [increment,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hc]) hn.le

theorem predictionMix187 (r : Readings E (Alphabet d) G) (p₀ : ℕ → ℕ)
    (pr : Finset Nat.Primes) (l : ℕ) (M : Rows d) (u v : Fin (Count d) → ℝ) (s : ℝ) :
    prediction d r p₀ pr l M (fun j => (1-s)*u j + s*v j) =
      (1-s)*prediction d r p₀ pr l M u + s*prediction d r p₀ pr l M v := by
  simp only [prediction,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Convexity of the signed discrepancy on the actual readings of 7.21.
The matrix and interpolation parameter are shared across the prefixes. -/
theorem mix187 (r : Readings E (Alphabet d) G) (sys : WindowPrice.System E)
    (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes) (M : Rows d) (u v : Fin (Count d) → ℝ)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    discrepancy d r sys p₀ pr M (fun j => (1-s)*u j + s*v j) ≤
      (1-s)*discrepancy d r sys p₀ pr M u + s*discrepancy d r sys p₀ pr M v := by
  simp only [discrepancy,prefixMean,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [predictionMix187]
  linarith only [incrementMix187 r sys pr (l.val+1) M u v s hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extensionMix187
#print axioms Erdos366.Skeleton.Neutral.incrementMix187
#print axioms Erdos366.Skeleton.Neutral.predictionMix187
#print axioms Erdos366.Skeleton.Neutral.mix187
