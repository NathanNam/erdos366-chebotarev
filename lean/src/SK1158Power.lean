import SK1157Overrun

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/- The sign averageP1158 and individual power bound are adapted from the local
   Beal/PowerPrice/Torus.lean. Keep the individual embedding bound visible
   instead of selecting an unspecified function with a mean bound. -/
open Real Finset Gauss PowerPrice
open scoped BigOperators RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 42000

lemma sign_energyP1158 {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp


variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

def signedP1158 (z : Var X ι → ℂ) (d : Var X ι → Bool) (j : Var X ι) :=
  if d j then -z j else z j

def radiusP1158 (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  PowerPrice.extend X (fun s i => α + ρ s i) (charges m α b (-b))

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Single

variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (radiusP1158 ρ m α b j))
include hz

lemma entryP1158 [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
    ‖MvPolynomial.eval₂Hom σ (signedP1158 z d) (R.trial.coeff s k x)‖ ≤
      exp (b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2) := by
  have h : ‖PowerPrice.mark (signedP1158 z d) s k‖ =
      exp (-b * pen (m s * exp (-2*α)) b k.val) := by
    unfold PowerPrice.mark
    split
    · rename_i h
      rw [norm_one, h, pen_zero, mul_zero, exp_zero]
    unfold signedP1158
    split
    · rw [norm_neg]; exact hz _
    · exact hz _
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact PowerPrice.pow_le (by positivity) hb _ (norm_nonneg _)

variable [Fintype (Var X ι → Bool)]

lemma energyP1158 (x : X) (s : S) :
    (𝔼 d, ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signedP1158, ite_mul, neg_mul]
  rw [sign_energyP1158, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz,
      show radiusP1158 (X:=X) ρ m α b _ = α + ρ s i from rfl]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h

lemma averageP1158 [Fintype X] (s : S) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energyP1158 R σ hz, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp

end Single


theorem arch1158 [Fintype S] [Fintype X] [Nonempty X]
    [Fintype (Var X ι → Bool)] (e : K →+* A) (α b : ℝ)
    (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ) (m : S → ℝ) (B : S → ℝ)
    (hb : 0 < b) (hm : ∀ s, 0 < m s)
    (hB : ∀ (σ : A →+* ℂ) s, ∑ i, exp (2 * ρ (σ.comp e) s i) *
      (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B s) :
    R.trial.Arch e (fun σ => radiusP1158 (ρ σ) m α b)
      (fun _ => ∑ s, b * (m s / 2 * B s)) id := by
  intro σ z hz
  refine ⟨fun d x => ∑ s, b * (m s * exp (-2*α)) / 2 *
    ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2, ?_, ?_⟩
  · intro d x k
    rw [exp_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun s _ => entryP1158 R σ hz d x s (k s) hb (hm s))
  · simp_rw [expect_sum_comm]
    exact sum_le_sum fun s _ => averageP1158 R σ hz s hb (hm s) (hB σ s)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sign_energyP1158
#print axioms Erdos366.Skeleton.Neutral.signedP1158
#print axioms Erdos366.Skeleton.Neutral.radiusP1158
#print axioms Erdos366.Skeleton.Neutral.entryP1158
#print axioms Erdos366.Skeleton.Neutral.energyP1158
#print axioms Erdos366.Skeleton.Neutral.averageP1158
#print axioms Erdos366.Skeleton.Neutral.arch1158
