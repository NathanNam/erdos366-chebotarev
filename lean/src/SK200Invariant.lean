import SK200ThetaWeighted
import SK183ScalarRun
import SK183BandCells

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


open Erdos366.Skeleton.ShortRows
omit [IsGalois ℚ E] in

/-- For invariant profiles the arithmetic label at each place can
be removed before summing over the places over a prime. -/
theorem invariantPole200 (D : Mesh) (i : S) (σ : Gal(E/ℚ))
    (hi : ∀ g u, d.scalar i g u = d.scalar i 1 u) {s ρ : ℝ}
    (hs : 0 < s) (hρ : 1 < ρ) :
    poleSum183 d D i σ s ρ = ∑ m ∈ Finset.range D.N,
      (d.scalar i 1 ((D.z m + D.z (m+1))/2) : ℝ) *
      ∑ p ∈ cellPrimes183 D s ρ m, Real.log p.val := by
  rw [poleCells183 d D i σ s ρ hs hρ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← one_mul ((d.scalar i 1 _ : ℝ) * _), ← Global366.sum_weights E p, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by
    rw [hi ((frob v.val)⁻¹ * σ)]
    rfl

theorem invariantMain200 (D : Mesh) (i : S)
    (hi : ∀ g u, d.scalar i g u = d.scalar i 1 u) (ρ : ℝ) :
    main183 d D i ρ = ∑ m ∈ Finset.range D.N,
      (d.scalar i 1 ((D.z m + D.z (m+1))/2) : ℝ) * (1/D.z m - ρ/D.z (m+1)) := by
  have hk : 0 < Module.finrank ℚ E := Module.finrank_pos
  unfold main183
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hk.ne'),mul_comm,
    ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card,
    ← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun m _ => by rw [hi g]

/-- The complete h = some i conclusion of 8.6 for an invariant
profile, on every sufficiently high band. -/
theorem invariantScalar200 (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))
    (hD : partition d D) (hi : ∀ g u, d.scalar i g u = d.scalar i 1 u)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      atBand d T D (some i) σ η (Real.exp δ) j := by
  refine scalarRun183 d T D i σ hD hη ⟨1,one_pos,fun δ hδ => ?_⟩
  have hr := Real.one_lt_exp_iff.mpr hδ.1
  let q := fun m => d.scalar i 1 ((D.z m + D.z (m+1))/2)
  filter_upwards [thetaWeighted200 D q hr (show 0 < η/3 by linarith)] with j hj
  rw [invariantMain200 d D i hi,
    invariantPole200 d D i σ hi (pow_pos (Real.exp_pos _) _) hr]
  exact hj

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.invariantPole200
#print axioms Erdos366.Skeleton.Neutral.invariantMain200
#print axioms Erdos366.Skeleton.Neutral.invariantScalar200
