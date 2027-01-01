import SK222Edges
import SK221MarkMesh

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


open Erdos366.Skeleton.ShortRows Chebyshev

/-- Each closed resonant interval lies inside the fixed-width half-open
interval. The strict lower inequality follows from the band ratio. -/
theorem envelope223 (D : Mesh) {s ρ : ℝ} (hs : 0 < s) (hρ : 1 < ρ) :
    (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val) / s ≤
    ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      (θ ((1/D.z m)*s) / s - θ ((1/D.z (m+1))*s) / s) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hn := Finset.mem_range.mp hm
  have ha := bandPos183 D hn.le
  have hb := bandPos183 D hn
  rw [mul_div_assoc,← sub_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ hs.le
  refine thetaIoc222 _ (mul_pos (div_pos one_pos hb) hs).le ?_ ?_
  · have hle : D.z m ≤ D.z (m+1) := D.increasing.monotoneOn hn.le hn (Nat.le_succ m)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left one_pos.le ha hle) hs.le
  · intro p hp
    have he := (cellIcc183 D s ρ hn p).mp hp
    rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,one_mul]
    exact ⟨(div_lt_div_of_pos_right (lt_mul_of_one_lt_left hs hρ) hb).trans_le he.1,he.2⟩

omit [IsGalois ℚ E] in
/-- Uniform upper constant for the full marked pole mass.
For each fixed ratio above one the threshold may depend on the ratio. -/
theorem upper223 (D : Mesh) (hn : 0 < n) (he : Even n) (hD : partition d D)
    {ρ ε : ℝ} (hρ : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) ≤ ρ^j*(4/3+ε) := by
  have ht : Tendsto (fun j : ℕ => ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      (θ ((1/D.z m)*ρ^j) / ρ^j - θ ((1/D.z (m+1))*ρ^j) / ρ^j))
      atTop (𝓝 (4/3)) := by
    rw [← mesh221 d D hn he hD]
    apply tendsto_finsetSum
    intro m hm
    have h := Finset.mem_range.mp hm
    exact ((thetaScale200 hρ (div_pos one_pos (bandPos183 D h.le))).sub
      (thetaScale200 hρ (div_pos one_pos (bandPos183 D h)))).const_mul _
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with j hj
  have hs := pow_pos (zero_lt_one.trans hρ) j
  exact ((div_le_iff₀ hs).mp ((envelope223 D hs hρ).trans hj.le)).trans_eq (mul_comm _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.envelope223
#print axioms Erdos366.Skeleton.Neutral.upper223
