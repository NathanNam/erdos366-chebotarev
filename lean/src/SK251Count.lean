import SK250End
import H57Estimate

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


/-- Sum a uniform coefficient estimate on the actual sensor index set.
The cardinality need not be a square and the array may vanish identically. -/
theorem count251 {I : Type} [Fintype I] {N : ℕ} (hN : 0 < N) (q : ℝ)
    (f : (I → Fin N) → ℝ) (hn : ∀ k, 0 ≤ f k)
    (h : ∀ k, f k ≤ Real.exp q * (Real.exp 1 * Real.sqrt N) ^ Fintype.card I) :
    (∑ k, (f k)^2) ≤ Real.exp (2*(q + (Fintype.card I : ℝ)*(1 + Real.log N))) := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hh := Finset.sum_le_card_nsmul Finset.univ (fun k => (f k)^2)
    ((Real.exp q * (Real.exp 1 * Real.sqrt N) ^ Fintype.card I)^2)
    (fun k _ => pow_le_pow_left₀ (hn k) (h k) 2)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at hh
  refine hh.trans_eq ?_
  rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_add,
    Real.exp_log hN', mul_pow, mul_pow, mul_pow, pow_right_comm (Real.sqrt (N:ℝ)),
    Real.sq_sqrt hN'.le]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.count251
