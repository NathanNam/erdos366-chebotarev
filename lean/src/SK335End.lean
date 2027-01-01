import SK296End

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


open Finset
section
variable {A : Type} [CommRing A]

def poly335 (n : ℕ) (c x : A) := ∑ k ∈ Finset.range n, (-(c*x))^k

/-- The extra term uses both new edges, and the dummy variable
multiplies only the correction, outside the truncated inverse. -/
def adjust335 (n : ℕ) (D c x a b : A) : A :=
  a + (1-D)*x*poly335 n c x*(b-c*a)

def couple335 (n : ℕ) (c x C : A) : A := poly335 n c x*(x+C)

theorem pair335 (n : ℕ) (D c p q t a b : A) :
    (1-D)*p*q ∣ adjust335 n D c (p*q*t) a b - a := by
  refine ⟨t*poly335 n c (p*q*t)*(b-c*a),?_⟩
  unfold adjust335
  ring

theorem denom335 (n : ℕ) (c x : A) :
    (1+c*x)*poly335 n c x = 1- (-(c*x))^n := by
  rw [poly335,mul_comm,← sub_neg_eq_add (1:A) (c*x),geom_sum_mul_neg]

theorem identity335 (n : ℕ) (D c x a b : A) :
    (1+c*x) * adjust335 n D c x a b - (a+x*b) =
      -(x*(b-c*a))*(D+(1-D)*(-(c*x))^n) := by
  unfold adjust335
  linear_combination (1-D)*x*(b-c*a) * denom335 n c x

theorem residual335 (n : ℕ) (c x C : A) :
    (1+c*x) * couple335 n c x C - (x+C) = -((-(c*x))^n)*(x+C) := by
  rw [couple335,← mul_assoc,denom335]
  ring

end

theorem lower335 (c x : ℂ) {r : ℝ} (h : ‖c*x‖ ≤ r) :
    1-r ≤ ‖1+c*x‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (-(c*x))
  rw [norm_one,norm_neg,sub_neg_eq_add] at hh
  exact le_trans (sub_le_sub_left h _) hh

theorem error335 (n : ℕ) (D c x a b : ℂ) {r : ℝ} (h : ‖c*x‖ ≤ r) (hr : r < 1)
    (hd : ‖D‖ ≤ 1) :
    ‖adjust335 n D c x a b - (a+x*b)/(1+c*x)‖ ≤
      ‖x*(b-c*a)‖ * (‖D‖ + 2*r^n) / (1-r) := by
  have hl := lower335 c x h
  have hpos : 0 < 1-r := by linarith
  have hn := norm_pos_iff.mp (hpos.trans_le hl)
  have ht : ‖1-D‖ ≤ 2 := by
    have := norm_sub_le (1:ℂ) D
    rw [norm_one] at this
    linarith
  apply (le_div_iff₀ hpos).mpr
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans ?_
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ hn,mul_comm (adjust335 ..),identity335,
    norm_mul,norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_mul,norm_pow,norm_neg]
  exact mul_le_mul ht (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by norm_num)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.poly335
#print axioms Erdos366.Skeleton.Neutral.adjust335
#print axioms Erdos366.Skeleton.Neutral.couple335
#print axioms Erdos366.Skeleton.Neutral.pair335
#print axioms Erdos366.Skeleton.Neutral.denom335
#print axioms Erdos366.Skeleton.Neutral.identity335
#print axioms Erdos366.Skeleton.Neutral.residual335
#print axioms Erdos366.Skeleton.Neutral.lower335
#print axioms Erdos366.Skeleton.Neutral.error335
