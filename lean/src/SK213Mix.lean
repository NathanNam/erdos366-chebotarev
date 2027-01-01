import SK213Moments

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
open scoped BigOperators RealInnerProductSpace
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

omit [∀ i, Nonempty (X i)] in
/-- Cancellation under one coordinate suffices for every off-diagonal
entry, irrespective of what is installed on the other coordinate. -/
theorem cross213 {i j : I} (h : j ≠ i) (f : X i → ℂ) (g : X j → ℂ)
    (hf : (𝔼 y, f y) = 0) :
    (𝔼 x : ∀ a, X a, ⟪f (x i), g (x j)⟫) = 0 := by
  have hf' : ∑ y, f y = 0 := by rw [← Fintype.card_smul_expect, hf, smul_zero]
  let k : {b // b ≠ i} := ⟨j,h⟩
  refine (Fintype.expect_equiv (Equiv.piSplitAt i X) _
    (fun p => ⟪f p.1, g (p.2 k)⟫) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product, expect_comm]
  refine expect_eq_zero fun z _ => ?_
  dsimp only
  rw [expect_eq_sum_div_card, ← sum_inner, hf', inner_zero_left, zero_div]

/-- Exact second moment of a linear form in the centered outputs of
independent packets. The off-diagonal terms vanish before estimation. -/
theorem mix213 (v : I → ℂ) (Y : ∀ i, X i → ℂ) (hY : ∀ i, (𝔼 x, Y i x) = 0) :
    (𝔼 x : ∀ i, X i, ‖∑ i, v i * Y i (x i)‖^2) =
      ∑ i, ‖v i‖^2 * (𝔼 x, ‖Y i x‖^2) := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simp_rw [real_inner_self_eq_norm_sq,norm_mul,mul_pow,← mul_expect]
    rw [expect_pi_eval (X:=X) i (fun x => ‖Y i x‖^2)]
  · intro j _ hj
    apply cross213 hj (fun x => v i * Y i x) (fun y => v j * Y j y)
    rw [← mul_expect, hY, mul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cross213
#print axioms Erdos366.Skeleton.Neutral.mix213
