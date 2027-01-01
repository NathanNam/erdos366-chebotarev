import SK280Cost
import SK259Pool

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
open scoped BigOperators
variable {K X J I : Type} [Field K] [NumberField K] {A : Env X}
  [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)

/-- The mean-square assumption is on all pairs, embeddings and samples together. The
pointwise signed excess need not have either sign individually. -/
theorem pool281 {q t m n y : ℝ} (hm : 0 < m) (hn : 0 < n) (hy : 1 ≤ y)
    (hE : (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, ‖φ ((P.win (0,k)).x x : K)‖^2) + 1 ≤ y^2) :
    let h := q+t
    let H := h + (m+n)/(2*y)
    let W := H + m + n
    let A := W/(H+m)
    let B := W/(H+n)
    let d := H*W/((H+m)*(H+n))
    (𝔼 k : I, 𝔼 φ : K →+* ℂ, 𝔼 x : X, samplePrice280 P k q t m n y φ x) ≤
      (m+n)/2 * Real.log (1+jointConstant/y) +
      (h+m+n)/2 - rawBetween (q,q+m) (-(t+n),-t)/2 +
      (m * Real.log A + n * Real.log B + h * Real.log d)/2 := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  simp only [samplePrice280,expect_add_distrib,Fintype.expect_const,← mul_expect,
    expect_sub_distrib,← expect_div]
  refine add_le_add (sub_le_sub (add_le_add (add_le_of_nonpos_right ?_) le_rfl) le_rfl) le_rfl
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((div_le_one (pow_pos hp 2)).mpr hE))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pool281
