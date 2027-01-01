import SK224End
import SK240End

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
open scoped BigOperators
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

/-- Average the reciprocal cell areas after rotating the place.
The right multiplier σ stays fixed. -/
def orbit243 (φ : Gal(E/ℚ)) (ρ : ℝ) : ℝ :=
  𝔼 r : Gal(E/ℚ), area224 d D i ((r*φ*r⁻¹)⁻¹*σ) ρ

omit [IsGalois ℚ E] in
theorem areas243 {M : ℝ}
    (h : ∀ φ : Gal(E/ℚ), M < orbit243 d D i σ φ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ φ, M ≤ orbit243 d D i σ φ (Real.exp δ) := by
  have ha : ∀ᶠ δ : ℝ in 𝓝 0, ∀ φ, M < orbit243 d D i σ φ (Real.exp δ) := by
    refine eventually_all.mpr fun φ => ?_
    have hc : Continuous (fun t => orbit243 d D i σ φ (Real.exp t)) := by
      simp only [orbit243,Fintype.expect_eq_sum_div_card,area224]
      refine Continuous.div_const (continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun m hm => ?_) _
      have hz := bandPos183 D (Finset.mem_range.mp hm).le
      exact continuous_const.mul ((continuous_const.div (Real.continuous_exp.mul continuous_const)
        (fun t => (mul_pos (Real.exp_pos t) hz).ne')).sub (Real.continuous_exp.div_const _))
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa only [Real.exp_zero] using h φ))
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp ha
  exact ⟨a,ha,fun δ hδ g => (hh (by rw [Real.dist_eq,sub_zero,abs_of_pos hδ.1]; exact hδ.2) g).le⟩

/-- All places over sufficiently large primes obey all simultaneous
conjugation identities. The threshold depends only on the field. -/
theorem good243 {ρ : ℝ} (hr : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Nat.Primes, ρ^j / D.z 0 < p.val →
      ∀ v : PPlace E p.val, ∀ r : Gal(E/ℚ),
      frob (r • v.val) = r * frob v.val * r⁻¹ := by
  let bad := {v : FinPlace E | ¬ ∀ r : Gal(E/ℚ), frob (r • v) = r * frob v * r⁻¹}
  have hb : bad.Finite := eventually_all.mpr (fun r => conjugate240 r)
  let K := hb.toFinset.sup (fun v => v.resPrime.val)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_ge_atTop ((K:ℝ)*D.z 0))] with j hj
  intro p hp v
  by_contra h
  have hk : v.val.resPrime.val ≤ K := Finset.le_sup (f := fun v : FinPlace E => v.resPrime.val)
    (hb.mem_toFinset.mpr h)
  rw [v.property] at hk
  have hle : (p.val:ℝ) ≤ K := by exact_mod_cast hk
  exact hp.not_ge (hle.trans ((le_div_iff₀ D.positive).mpr hj))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.orbit243
#print axioms Erdos366.Skeleton.Neutral.areas243
#print axioms Erdos366.Skeleton.Neutral.good243
