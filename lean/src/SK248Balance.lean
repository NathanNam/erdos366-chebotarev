import SK243End
import SK200Invariant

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
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- The mesh term for the collapsed orders is the unnormalised main term. -/
theorem mesh248 (ρ : ℝ) :
    (∑ m ∈ Finset.range D.N, (↑(∑ g : Gal(E/ℚ),
      d.scalar i g ((D.z m+D.z (m+1))/2)) : ℝ) * (1/D.z m - ρ/D.z (m+1))) =
      Fintype.card (Gal(E/ℚ)) * main183 d D i ρ := by
  have hk : 0 < Module.finrank ℚ E := Module.finrank_pos
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,main183,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  simp only [Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

/-- A budget sum over every multiplier has positive slack growing
without bound on each sufficiently fine geometric sequence. -/
theorem pool248 (C : ℝ) (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      ∀ᶠ j : ℕ in atTop,
        (Fintype.card (Gal(E/ℚ)) : ℝ) * C <
          (Fintype.card (Gal(E/ℚ)) : ℝ) * (ρ^j * (-delta d (some i)+η)) +
          (∑ m ∈ Finset.range D.N, (↑(∑ g : Gal(E/ℚ), d.scalar i g ((D.z m+D.z (m+1))/2)) : ℝ) *
            ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) := by
  obtain ⟨a,ha,H⟩ := mainMargin183 d D i hD hη
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ
  let N : ℝ := Fintype.card (Gal(E/ℚ))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  let q := fun m => ∑ g : Gal(E/ℚ), d.scalar i g ((D.z m + D.z (m+1))/2)
  have H₀ : N * delta d (some i) - (N*η)/3 < N * main183 d D i ρ := by
    rw [mul_div_assoc,← mul_sub]
    exact mul_lt_mul_of_pos_left (H δ hδ) hN
  have hs := eventuallyMargin183 (C := N*C) hr (mul_pos hN hη) H₀
    (f := fun j => ∑ m ∈ Finset.range D.N, (q m : ℝ) *
        ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val) (by
      rw [← mesh248]
      exact thetaWeighted200 D q hr (show 0 < N*η/3 by positivity))
  filter_upwards [hs] with j hj
  rw [show (Fintype.card (Gal(E/ℚ)) : ℝ) = N from rfl,
    show N * (ρ^j * (-delta d (some i)+η)) =
      ρ^j * (-(N*delta d (some i))+N*η) by ring]
  -- The finite collapsed sum is substituted separately.
  exact hj


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mesh248
#print axioms Erdos366.Skeleton.Neutral.pool248
