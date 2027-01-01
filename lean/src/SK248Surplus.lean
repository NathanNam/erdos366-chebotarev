import SK248Collapse
import SK248Balance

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

/-- Total surplus can dominate any constant per multiplier without
an estimate of how primes are distributed among automorphisms. -/
theorem surplus248 (C : ℝ) (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      ∀ᶠ j : ℕ in atTop, ∃ σ : Gal(E/ℚ),
        C < ρ^j * (-delta d (some i) + η) + poleSum183 d D i σ (ρ^j) ρ := by
  obtain ⟨a,ha,H⟩ := pool248 d D i C hD hη
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  filter_upwards [H δ hδ] with j hj
  by_contra! hx
  have h := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hx σ)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,collapse248 d D i (pow_pos (zero_lt_one.trans hr) j) hr] at h
  exact hj.not_ge h

/-- Uniform in arbitrary label profiles, with the multiplier
chosen after the band. -/
theorem someLabel248 (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      ∃ σ : Gal(E/ℚ), atBand d T D (some i) σ η (Real.exp δ) j := by
  obtain ⟨a,ha,H⟩ := surplus248 d D i
    (|Real.log (discr E)| / Module.finrank ℚ E + 1) hD hη
  refine ⟨a,ha,fun δ hδ => ?_⟩
  filter_upwards [H δ hδ] with j hj
  obtain ⟨σ,hσ⟩ := hj
  exact ⟨σ,scalarAt183 d T D i σ η (Real.exp δ) j (Real.one_lt_exp_iff.mpr hδ.1)
    (poleMean183 d D i σ _ _) hσ⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.surplus248
#print axioms Erdos366.Skeleton.Neutral.someLabel248
