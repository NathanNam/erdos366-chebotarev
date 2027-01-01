import SK315End
import SK309End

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (D : Mesh)

theorem bound317 (w : ℕ → ℕ) {b r : ℕ} [NeZero b] (hc : r.Coprime b)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (∑ m ∈ Finset.range D.N, (w m : ℝ) *
      ∑ p ∈ band315 D (ρ^j) ρ b r m, Real.log p.val) ≤ ρ^j*
        ((Nat.totient b : ℝ)⁻¹ * (∑ m ∈ Finset.range D.N, (w m : ℝ) *
        (1/D.z m - 1/D.z (m+1))) + ε) := by
  have ht : Tendsto (fun j : ℕ => ∑ m ∈ Finset.range D.N, (w m : ℝ) *
      (theta315 b r ((1/D.z m)*ρ^j) / ρ^j - theta315 b r ((1/D.z (m+1))*ρ^j) / ρ^j))
      atTop (𝓝 ((Nat.totient b : ℝ)⁻¹ * (∑ m ∈ Finset.range D.N, (w m : ℝ) *
        (1/D.z m - 1/D.z (m+1))))) := by
    rw [Finset.mul_sum]
    apply tendsto_finsetSum
    intro m hm
    have h := Finset.mem_range.mp hm
    rw [mul_left_comm _ (w m : ℝ),mul_sub]
    exact ((scale315 hc hr (div_pos one_pos (bandPos183 D h.le))).sub
      (scale315 hc hr (div_pos one_pos (bandPos183 D h)))).const_mul _
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with j hj
  have hs := pow_pos (zero_lt_one.trans hr) j
  exact ((div_le_iff₀ hs).mp ((envelope315 D b r w hs hr).trans hj.le)).trans_eq (mul_comm _ _)

omit [IsGalois ℚ E] in
theorem third317 (hn : 0 < n) (he : Even n) (hD : partition d D)
    {r : ℕ} (hc : r.Coprime 3) {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
      ∑ p ∈ band315 D (ρ^j) ρ 3 r m, Real.log p.val) ≤ ρ^j*(2/3+ε) := by
  have h := bound317 D (order221 D) hc hr hε
  rw [mesh221 d D hn he hD,show Nat.totient 3 = 2 from Nat.totient_prime Nat.prime_three,
      show ((↑(2:ℕ) : ℝ)⁻¹ * (4/3)) = 2/3 by norm_num] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bound317
#print axioms Erdos366.Skeleton.Neutral.third317
