import SK210Penalty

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

open Asymptotic
variable {K : Type} [Field K] [NumberField K]

/-- Remove the same cold charge across all infinite places. The field of
the norm estimate is independent of the field of the finite debit. -/
theorem base210 (F : Type) [Field F] [NumberField F] {d d' a p c t W : ℝ}
    (B : InfinitePlace F → ℝ)
    (hp : d' ≤ ∑ v : InfinitePlace F, (Place.inf v).weight *
      (B v + (c-p) + t*(c-p)))
    (hw : d ≤ d' + W * (c-p))
    (ha : (∑ v : InfinitePlace F, (Place.inf v).weight * B v) ≤ a) :
    d ≤ a + (1 + W + t)*(c-p) := by
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Place.sum_weight_inf,one_mul] at hp
  linarith only [hp,hw,ha]

/-- The arbitrary positive tolerance tends to zero only after the zoom
inequality has been applied at each fixed tolerance. -/
theorem close210 {a c H κ W : ℝ} (h : ∀ ε : ℝ, 0 < ε →
    a ≤ c + (1 + W + κ/ε)*(ε*H)) : a ≤ c + κ*H := by
  have ht : Tendsto (fun ε => c + κ*H + (1+W)*ε*H) (𝓝[>] (0:ℝ)) (𝓝 (c+κ*H)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero,zero_mul,add_zero] using
      ((h0.const_mul (1+W)).mul_const H).const_add (c+κ*H)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  exact (h ε hp).trans_eq (by field_simp; ring)

/-- Ordered zoom comparison, using the same extension of the finite
system as the power price lower estimate. -/
theorem pay210 {ι : Type} (u : Ultrafilter ι) {A H C κ W : ℝ}
    (hk : 0 < κ) (hw : 0 ≤ W) (D : ι → ℝ) (hD : const u A ≤ mk u D)
    (E L : ℝ → ι → ℝ)
    (he : ∀ ε, 0 < ε → mk u (E ε) ≤ const u C)
    (hl : ∀ ε, 0 < ε → mk u (L ε) ≤ const u (ε*H))
    (h : ∀ ε, 0 < ε → ∀ i, D i ≤ E ε i + (1 + W + κ/ε)*L ε i) :
    A ≤ C + κ*H := by
  refine close210 (W := W) fun ε hε => (const_le (u := u)).mp ?_
  refine hD.trans ((monotone_mk (h ε hε)).trans ?_)
  rw [mk_add,mk_const_mul,map_add,const_mul]
  exact add_le_add (he ε hε) (smul_le_smul_of_nonneg_left (hl ε hε) (by positivity))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.base210
#print axioms Erdos366.Skeleton.Neutral.close210
#print axioms Erdos366.Skeleton.Neutral.pay210
