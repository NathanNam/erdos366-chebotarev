import SK1173End
import SK1158Power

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


open Real Finset Gauss PowerPrice
open scoped BigOperators RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 42000

variable {K A X S : Type} {ι : S → Type} [Field K] [Field A]

variable (M : S → Prop)

def mixedRadius1176 (ρ : ∀ s, ι s → ℝ) (m : S → ℝ) (α b : ℝ) : Var X ι → ℝ :=
  PowerPrice.extend X (fun s i => if M s then α + ρ s i else ρ s i) (masked1172 M m α b (-b))

variable [∀ s, Fintype (ι s)] (R : Rig A X ι)

section Single

variable (σ : A →+* ℂ) {ρ : ∀ s, ι s → ℝ} {m : S → ℝ} {α b : ℝ}
  {z : Var X ι → ℂ} (hz : ∀ j, ‖z j‖ = exp (mixedRadius1176 M ρ m α b j))
include hz

lemma entry1176 [Fintype S] [Finite X] [Nonempty X] (d : Var X ι → Bool) (x : X)
    (s : S) (hs : M s) (k : Fin (Nat.card X)) (hb : 0 < b) (hm : 0 < m s) :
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
    · rw [norm_neg]; simpa only [mixedRadius1176,PowerPrice.extend,Sum.elim_inr,masked1172,hs,↓reduceIte,charges] using hz (.inr (s,k))
    · simpa only [mixedRadius1176,PowerPrice.extend,Sum.elim_inr,masked1172,hs,↓reduceIte,charges] using hz (.inr (s,k))
  rw [R.trial_eval, norm_mul, norm_pow, h]
  exact PowerPrice.pow_le (by positivity) hb _ (norm_nonneg _)

variable [Fintype (Var X ι → Bool)]

lemma energy1176 (x : X) (s : S) (hs : M s) :
    (𝔼 d, ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2) =
      exp (2 * α) * ∑ i, exp (2 * ρ s i) * ‖σ (R.coeff s i x)‖ ^ 2 := by
  simp only [Rig.signal, sig, signedP1158, ite_mul, neg_mul]
  rw [sign_energyP1158, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, hz,
      show mixedRadius1176 M (X:=X) ρ m α b (.inl ⟨s,i⟩) = α + ρ s i from by simp [mixedRadius1176,PowerPrice.extend,hs]]
    simp only [sq, two_mul, exp_add]; ac_rfl
  · intro i j h
    simpa using h

lemma average1176 [Fintype X] (s : S) (hs : M s) {B : ℝ} (hb : 0 < b) (hm : 0 < m s)
    (h : ∑ i, exp (2 * ρ s i) * (𝔼 x, ‖σ (R.coeff s i x)‖ ^ 2) ≤ B) :
    (𝔼 d, 𝔼 x, b * (m s * exp (-2*α)) / 2 * ‖R.signal σ (sig (signedP1158 z d)) s x‖ ^ 2)
      ≤ b * (m s / 2 * B) := by
  rw [expect_comm]
  simp_rw [← mul_expect, energy1176 M R σ hz _ _ hs, ← mul_expect, expect_sum_comm, ← mul_expect]
  rw [neg_mul, exp_neg]
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity)) hb.le)
  field_simp

end Single




end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixedRadius1176
#print axioms Erdos366.Skeleton.Neutral.entry1176
#print axioms Erdos366.Skeleton.Neutral.energy1176
#print axioms Erdos366.Skeleton.Neutral.average1176
