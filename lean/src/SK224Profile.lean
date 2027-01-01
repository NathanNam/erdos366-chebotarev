import SK183Grid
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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

def area224 (g : Gal(E/ℚ)) (ρ : ℝ) :=
  ∑ m ∈ Finset.range D.N, (d.scalar i g ((D.z m + D.z (m+1))/2) : ℝ) *
    (1/(ρ * D.z m) - ρ/D.z (m+1))

omit [IsGalois ℚ E] in
theorem areas224 {M : ℝ}
    (h : ∀ g : Gal(E/ℚ), M < area224 d D i g 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ g, M ≤ area224 d D i g (Real.exp δ) := by
  have ha : ∀ᶠ δ : ℝ in 𝓝 0, ∀ g, M < area224 d D i g (Real.exp δ) := by
    refine eventually_all.mpr fun g => ?_
    have hc : Continuous (fun t => area224 d D i g (Real.exp t)) := by
      unfold area224
      refine continuous_finsetSum _ (fun m hm => ?_)
      have hz := bandPos183 D (Finset.mem_range.mp hm).le
      exact continuous_const.mul ((continuous_const.div (Real.continuous_exp.mul continuous_const)
        (fun t => (mul_pos (Real.exp_pos t) hz).ne')).sub (Real.continuous_exp.div_const _))
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa only [Real.exp_zero] using h g))
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp ha
  exact ⟨a,ha,fun δ hδ g => (hh (by rw [Real.dist_eq,sub_zero,abs_of_pos hδ.1]; exact hδ.2) g).le⟩

omit [IsGalois ℚ E] in
theorem sumScalar224 {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ) (v : FinPlace E) :
    (∑ m ∈ Finset.range D.N,
      (d.scalar i ((frob v)⁻¹ * σ) ((D.z m + D.z (m+1))/2) : ℝ) *
        (if resonant D s ρ v.resPrime m then (v.resPrime.val : ℝ)/s else 0)) =
      (scalarQ183 d D i σ s ρ v : ℝ) * (v.resPrime.val/s) := by
  by_cases ha : ∃ m, resonant D s ρ v.resPrime m
  · obtain ⟨m,hm⟩ := ha
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hm.1),ite_eq_left hm,
      scalarOn183 d D i σ hs hr v m hm]
    intro l _ hl
    rw [ite_eq_right (fun h => hl (resonantUnique183 D hs hr h hm)),mul_zero]
  rw [scalarOff183 d D i σ s ρ v ha,Nat.cast_zero,zero_mul]
  exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (fun h => ha ⟨l,h⟩),mul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.area224
#print axioms Erdos366.Skeleton.Neutral.areas224
#print axioms Erdos366.Skeleton.Neutral.sumScalar224
