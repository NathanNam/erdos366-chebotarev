import SK224PerPlace
import SK224Subset
import SK224Window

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

omit [IsGalois ℚ E] in
theorem average224 {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hm : ∀ g, M ≤ area224 d D i g (Real.exp δ)) :
    let ρ := Real.exp δ
    let C := Real.log (D.z D.N)-Real.log (D.z 0)+1
    ∀ᶠ L : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      M*((L:ℝ)*δ-C) ≤ δ * ∑ k ∈ Finset.range L,
        poleSum183 d D i σ (ρ^(j+k)) ρ / ρ^(j+k) := by
  intro ρ C
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ
  have hc : 0 ≤ 1-1/ρ := sub_nonneg.mpr (div_le_self one_pos.le hr.le)
  have hd : 1-1/ρ ≤ δ := by
    have ht := Real.add_one_le_exp (-δ)
    rw [Real.exp_neg,← one_div] at ht
    change 1-1/Real.exp δ ≤ δ
    linarith only [ht]
  filter_upwards [window224 D hr] with L hL
  filter_upwards [hL] with j hj
  obtain ⟨Q,hQ,h⟩ := hj
  have he : Real.log ρ = δ := Real.log_exp _
  rw [he] at h
  apply le_trans (mul_le_mul_of_nonneg_left h hM)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun p hp =>
    perPrime224 d D i σ hr hm j L p (hQ p hp).1 (hQ p hp).2)
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    subset224 d D i σ Q (s := ρ^(j+k)) (ρ := ρ) (pow_pos (Real.exp_pos _) _)) hc).trans
    (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun k _ =>
      div_nonneg (poleNonneg224 d D i σ _ _) (pow_pos (Real.exp_pos _) _).le))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average224
