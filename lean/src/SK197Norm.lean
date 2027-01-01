import SK196System
import OAI.NumberTheory.Beal.Gauss.BatchArch

namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "Qbar" => AlgebraicClosure ℚ

open NumberField Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators


variable {X : Type} [Fintype X] {n : ℕ}

/-- Separate the word from its independent coefficient indices. In contrast
to the absolute sum estimate in Gauss.BatchArch, this is an identity of
squares and requires neither coefficient placeholders nor a unit row. -/
theorem normFactor197 {R : Type} [CommSemiring R] (t : Fam R X) [Fintype t.idx]
    (V : View Plane X) (hv : V.Separates) (s : Finset (Fin n → X))
    [Fintype (((Fam.view _ V).tmul t).batch s).idx] (φ : R →+* ℂ) :
    (∑ a, ‖φ ((((Fam.view _ V).tmul t).batch s).total a)‖ ^ 2) =
      ∑ w : s, ∏ j, ∑ k, ‖φ (t.coeff (w.val j) k)‖ ^ 2 := by
  let P := ((Fam.view _ V).tmul t).batch s
  let enc (p : s × (Fin n → t.idx)) : P.idx :=
    fun j => (V.encode (p.1.val j), p.2 j)
  have hinj : Function.Injective enc := by
    intro x y h
    apply Prod.ext
    · exact Subtype.ext (funext fun j => hv.injective (congrArg Prod.fst (congrFun h j)))
    · exact funext fun j => congrArg Prod.snd (congrFun h j)
  let D := Finset.univ.image enc
  have outside (a) (_ : a ∈ Finset.univ) (ha : a ∉ D) : ‖φ (P.total a)‖ ^ 2 = 0 := by
    suffices P.total a = 0 by simp [this]
    by_contra h
    obtain ⟨w,hw,he⟩ := Fam.total_batch_ne (V := V) t a h
    exact ha (Finset.mem_image.mpr ⟨(⟨w,hw⟩,fun j => (a j).2),Finset.mem_univ _,
      funext fun j => Prod.ext (he j) rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ D) outside, Finset.sum_image hinj.injOn,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : P.total (enc (w,k)) = ∏ j, t.coeff (w.val j) (k j) :=
    Fam.total_batch_encode t hv w.val w.property k
  rw [e, map_prod, norm_prod, Finset.prod_pow]

variable [Nonempty X]

/-- Use typicality on the shifted nonnegative profile only. The constant
shift contributes exactly δ C after subtracting it on every letter. -/
theorem normShift197 {s : Finset (Fin n → X)} {δ : ℝ} (hs : Gauss.Trial.Typical s δ)
    (b : X → ℝ) (C : ℝ) (hb : ∀ x, 0 ≤ b x + C) (w : s) :
    (∑ j, b (w.val j)) ≤ n * ((1+δ) * (𝔼 x, b x) + δ*C) := by
  have h := hs w.val w.property (fun x => b x + C) hb
  rw [Nat.card_eq_fintype_card, ← Fintype.expect_eq_sum_div_card,
    Finset.expect_add_distrib, Fintype.expect_const, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- Frobenius norm of the complete batch. All coefficient indices are
summed, so the only dimension term is half the logarithm of the number
of possible letters. No choice of a unit coefficient is needed. -/
theorem norm197 {K ν : Type} [Field K]
    (t : Fam (MvPolynomial (Option ν) K) X) [Fintype t.idx]
    (V : View Plane X) (hv : V.Separates) (s : Finset (Fin n → X))
    [Fintype (((Fam.view _ V).tmul t).batch s).idx] {δ : ℝ} (hs : Gauss.Trial.Typical s δ)
    (σ : K →+* ℂ) (z : Option ν → ℂ) (b : X → ℝ) (C : ℝ) (hb : ∀ x, 0 ≤ b x + C)
    (ht : ∀ x, (∑ k, ‖MvPolynomial.eval₂Hom σ z (t.coeff x k)‖^2) ≤ Real.exp (2*b x)) :
    Real.sqrt (∑ a, ‖MvPolynomial.eval₂Hom σ z
      ((((Fam.view _ V).tmul t).batch s).total a)‖^2) ≤
      Real.exp (n * (Real.log (Nat.card X)/2 + (1+δ)*(𝔼 x, b x) + δ*C)) := by
  have hc : (Fintype.card s : ℝ) ≤ Real.exp (n * Real.log (Nat.card X)) := by
    rw [Nat.card_eq_fintype_card, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hc' : Fintype.card s ≤ Fintype.card X ^ n := by
      simpa using Fintype.card_subtype_le (fun x => x ∈ s)
    exact_mod_cast hc'
  rw [Real.sqrt_le_iff, normFactor197 t V hv s]
  refine ⟨(Real.exp_pos _).le, ?_⟩
  let M := 2 * (n * ((1+δ) * (𝔼 x, b x) + δ*C))
  apply le_trans (b := ∑ _ : s, Real.exp M)
  · refine Finset.sum_le_sum fun w _ => ?_
    apply (Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun j _ => ht (w.val j))).trans
    rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (normShift197 hs b C hb w) (by norm_num)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos M).le).trans
  rw [← Real.exp_add, sq, ← Real.exp_add]
  unfold M
  exact le_of_eq (congrArg Real.exp (by ring))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.normFactor197
#print axioms Erdos366.Skeleton.Neutral.normShift197
#print axioms Erdos366.Skeleton.Neutral.norm197
