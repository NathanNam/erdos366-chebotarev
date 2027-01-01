import B211Fit

namespace Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge

variable {K X ν Y I : Type} [Field K] [NumberField K]
variable {n D a : ℕ} {t δ E F : ℝ}
variable {U : Finset (FinPlace K)} {P : Finset Nat.Primes}
variable {m : ℕ} {c : Place K → K}

/-- One denominator and one family of multipliers work at the given
power for every vector satisfying the proven other-place bounds. -/
def ChoiceAt (U : Finset (FinPlace K)) (P : Finset Nat.Primes)
    (a n m : ℕ) (F E δ t : ℝ) (c : Place K → K) : Prop :=
  0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
  (∃ z : Place K → 𝓞 K, ∀ v ∈ infinity K, c v = (z v : K) / (m : K)) ∧
  (∀ v ∈ infinity K, c v ≠ 0 ∧
    (∀ w ∈ U, w.abv (c v) ≤ Real.exp (-precision K F E * n)) ∧
    (∀ w : FinPlace K, w.resPrime ∈ P → w.abv (c v) ≤ Real.exp (n*(δ/(2*t))))) ∧
  ∀ {Y : Type} [Fintype Y] (V : Y → K) (Z : Place K → Y → K),
    (∀ y, IsIntegral ℤ (V y)) → Allowed a n F Z → Fits U P a n m E δ t c V Z

theorem glue (hU : ∀ w : FinPlace K, w.resPrime.val ∣ a → w ∈ U)
    (hF : 0 ≤ F) (hE : 0 < E) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ P : Finset Nat.Primes, Avoids U P ∧
      ∀ᶠ n : ℕ in atTop, ∃ m c, ChoiceAt U P a n m F E δ t c := by
  have hp : 0 < precision K F E := by unfold precision; positivity
  obtain ⟨P,hP,hm⟩ := corrections (disjoint_finite U) hp hδ ht
  have hav : Avoids U P := fun w hw =>
    hP w (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  refine ⟨P,hav,?_⟩
  filter_upwards [hm,eventually_gt_atTop 0] with n h hn
  obtain ⟨m,z,c,hm,hpr,hz,hc,hv⟩ := h
  refine ⟨m,c,hm,hpr,⟨z,hz⟩,fun v h => ⟨(hc v h).1,
    fun w hw => (hc v h).2.2.1 (.fin w) (Finset.mem_image_of_mem _ hw),
    (hc v h).2.2.2.1⟩,?_⟩
  intro Y _ V Z hV hZ
  have herr (w : Place K) (hw : w ∈ infinity K ∪ U.image Place.fin) :
      placeNorm w (corrected (infinity K) c V Z -
        (V - if w ∈ infinity K then Z w else 0)) ≤ Real.exp (-E * n) :=
    ((hv V Z).1 w hw _ (place_seminorm w) (n*F : ℝ)
      (fun v hv => (hZ v hv).2.1 w)).trans (Real.exp_le_exp.mpr (precise w hn F E))
  refine ⟨clear_all hm hz hV hZ,?_,?_,?_,?_,?_⟩
  · intro v
    simpa only [inf_mem, ite_true] using
      herr (.inf v) (Finset.mem_union_left _ (inf_mem v))
  · intro w hw
    simpa only [fin_not_mem, ite_false, sub_zero] using
      herr (.fin w) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  · intro w hw v hmem
    rw [(place_seminorm (.fin w)).smul]
    refine (mul_le_mul ((hc v hmem).2.2.1 (.fin w) (Finset.mem_image_of_mem _ hw))
      ((hZ v hmem).2.1 (.fin w)) ((place_seminorm _).nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he := precise (.fin w) hn F E
    rw [arch_eq_zero (by simp),zero_add] at he
    exact he
  · intro w hw
    exact (hv V Z).2 w _ (place_seminorm _) (integral_unit w hV)
      (fun v hmem => (hZ v hmem).2.2 w (mt (hU w) hw))
  · intro w hw v hmem
    rw [(place_seminorm (.fin w)).smul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((hZ v hmem).2.2 w (fun h => hav w (hU w h) hw))).trans
      ((hc v hmem).2.2.2.1 w hw)


end
end Erdos366.Prices.Other
