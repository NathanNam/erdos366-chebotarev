import SK142Calls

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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice
variable {C : Type} [Fintype C] (a : Plan d G) (j : C → Alphabet d)
  (pr : Finset Nat.Primes) (l : ℕ)

omit [IsGalois ℚ E] in
theorem fullCapacity89 :
    capacity d a pr j l = reducedCapacity d a j pr l ((G:ℝ)^300) 0 +
      reducedCapacity d a j pr l 0 ((G:ℝ)^250) := by
  simp only [capacity, capWindows, reducedCapacity, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, Finset.sum_add_distrib, add_mul, add_div]

omit [IsGalois ℚ E] in
theorem linearCapacity89 (m u : ℝ) (hg : 1 ≤ G) :
    reducedCapacity d a j pr l m u =
      (m / (G:ℝ)^300) * reducedCapacity d a j pr l ((G:ℝ)^300) 0 +
      (u / (G:ℝ)^250) * reducedCapacity d a j pr l 0 ((G:ℝ)^250) := by
  have hm : m / (G:ℝ)^300 * (G:ℝ)^300 = m := div_mul_cancel₀ _ (by positivity)
  have hu : u / (G:ℝ)^250 * (G:ℝ)^250 = u := div_mul_cancel₀ _ (by positivity)
  simp only [reducedCapacity, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    ← mul_div_assoc, ← add_div, ← mul_assoc, ← add_mul]
  apply congrArg (fun z : ℝ => z / normalizer (restrictTo d a j))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum, mul_left_comm (m / (G:ℝ)^300),
    mul_left_comm (u / (G:ℝ)^250), hm, hu]

omit [IsGalois ℚ E] [NumberField E] in
private theorem pullTaps89 {Ω Ξ : Type} {A : Env Ω} {H : Env Ξ}
    {f : Ξ → Ω} (hf : H.Local A f) (X : Test E A) (ht : X.Taps) :
    (X.pull hf).Taps := by
  induction X using Test.induct2 with
  | zero => rw [map_zero]; exact Test.all_zero _
  | tap t h =>
    rw [Test.tap, Test.pull_run, Cmd.pull]
    exact Test.all_tap _ _ _
  | win w D h => exact ((Test.all_win _ w D h).mp ht).elim
  | add x y hx hy =>
    rw [map_add]
    exact (Test.all_add _ _ _).mpr ⟨hx ((Test.all_add _ _ _).mp ht).1,
      hy ((Test.all_add _ _ _).mp ht).2⟩

omit [IsGalois ℚ E] in
theorem backgroundTaps89 : (restrictTo d a j).background.Taps := by
  simp only [restrictTo, Test.Taps, Test.all_sum]
  intro i _ c _
  apply pullTaps89
  simp only [tapped, Test.Taps, Test.all_add, Test.all_sum, Test.all_tap,
    implies_true, and_true]
  exact (a.pkt i (j c)).only

omit [IsGalois ℚ E] in
theorem extraTaps89 {D : Type} [Fintype D] (r : Readings E C G)
    (M : Matrix D C (𝓞 E)) (h : D → ℝ) : (ground r + extension r M h).Taps := by
  simp only [ground, extension, Test.Taps, Test.all_add, Test.all_sum,
    Test.all_tap, implies_true, and_self]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fullCapacity89
#print axioms Erdos366.Skeleton.Neutral.linearCapacity89
#print axioms Erdos366.Skeleton.Neutral.backgroundTaps89
#print axioms Erdos366.Skeleton.Neutral.extraTaps89
