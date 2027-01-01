import SK200Theta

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

/-- Upper prime mass for a subset of the whole range, retaining a closed
right endpoint. -/
theorem thetaUpper202 (T : Finset Nat.Primes) {b : ℝ} (hb : 0 ≤ b)
    (hT : ∀ p ∈ T, (p.val : ℝ) ≤ b) :
    (∑ p ∈ T, Real.log p.val) ≤ θ b := by
  let toNat : Nat.Primes → ℕ := fun p => p.val
  have he : (∑ p ∈ T, Real.log p.val) =
      ∑ p ∈ T.image toNat, Real.log ((p : ℕ) : ℝ) := by
    rw [Finset.sum_image (show Set.InjOn toNat T from fun _ _ _ _ h => Subtype.ext h)]
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨q.property.pos,(Nat.le_floor_iff hb).mpr (hT q hq)⟩,q.property⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

/-- A fixed-mesh bound uniform in the index of the band. No separation
between individual resonant cells is needed. -/
theorem logUpper202 (D : Mesh) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop,
      (∑ p ∈ (finiteResonant183 D (ρ^j) ρ).toFinset, Real.log p.val / p.val) ≤
        D.z D.N * (2 * (1 / D.z 0)) := by
  have hb := div_pos one_pos D.positive
  have hd := bandPos183 D le_rfl
  have hl : 1 / D.z 0 < 2 * (1 / D.z 0) := by linarith only [hb]
  filter_upwards [(thetaScale200 hρ hb).eventually (gt_mem_nhds hl)] with j hj
  let T := (finiteResonant183 D (ρ^j) ρ).toFinset
  have hs := pow_pos (zero_lt_one.trans hρ) j
  have bound (p : Nat.Primes) (hp : p ∈ T) :
      (p.val : ℝ) ∈ Set.Icc (ρ * ρ^j / D.z D.N) (ρ^j / D.z 0) := by
    obtain ⟨m,hm⟩ := (Set.Finite.mem_toFinset _).mp hp
    exact resonantOuter183 D hm
  have hu := thetaUpper202 T (mul_pos hb hs).le (fun p hp => by
    rw [div_mul_eq_mul_div,one_mul]
    exact (bound p hp).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hu hs.le).trans (le_of_lt hj)) hd.le)
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have h₁ := (le_mul_of_one_le_left hs.le hρ.le).trans
    ((div_le_iff₀ hd).mp (bound p hp).1)
  have hp₀ : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hlp : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_le)
  rw [← mul_div_assoc,div_le_div_iff₀ hp₀ hs]
  exact (mul_le_mul_of_nonneg_left h₁ hlp).trans_eq (by ac_rfl)

theorem log202 (D : Mesh) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C > (0:ℝ), ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      (∑ p ∈ (finiteResonant183 D (ρ^j) ρ).toFinset, Real.log p.val / p.val) ≤ C :=
  ⟨_,mul_pos (bandPos183 D le_rfl) (mul_pos two_pos (div_pos one_pos D.positive)),
    eventually_atTop.1 (logUpper202 D hρ)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.thetaUpper202
#print axioms Erdos366.Skeleton.Neutral.logUpper202
#print axioms Erdos366.Skeleton.Neutral.log202
