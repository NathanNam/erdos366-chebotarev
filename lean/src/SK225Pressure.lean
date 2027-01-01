import SK223Budget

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- After a fixed number of steps, any persistent small row must lie
on a marked line, and its matching cost must strictly exceed the stable
allowance. The row may change by a scalar from one step to the next. -/
theorem over225 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T) (hD : partition d D)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ t : ℕ, j+K ≤ t →
      ∀ z : Row E, z ≠ 0 →
        z ∈ rowBall183 (boxes221 d T D σ (ρ^t) ρ) (ρ^t*(-(2:ℝ)/3-ε/2)) →
        rowHeight z ≤ (flagMass T/2+2)*ρ^j →
        ∃ g : Gal(E/ℚ), z 0 * g y = z 1 * g x ∧
          ρ^t*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^t) ρ := by
  let : Fintype (dirs223 x y T) := (dirsFinite223 hT).fintype
  obtain ⟨C,hC,hsw⟩ := switch183 (forms223 x y T)
  let M : ℝ := Fintype.card (dirs223 x y T)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hd : 0 < ε/4 := by positivity
  obtain ⟨K,hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually
    (eventually_gt_atTop (M*(flagMass T/2+2+C)/(ε/4)))).exists
  have h₀ := (div_lt_iff₀ hd).mp hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp (budget223 d T D σ hn he hx hT hst hD hr hε)
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop N] with j hj
  intro t ht z hz hb hu
  by_contra! hbad
  obtain ⟨_,a,m,ha,hma,harch,hfin⟩ :=
    hN t (by omega) z hz hb.1 hbad
  have hlo := hsw z (ha.add (hasMean_arch (ρ^t*(-(2:ℝ)/3-ε/2)))) (by
    rintro (v|v)
    · rw [arch_eq (by simp)]
      exact Or.inl ((rowInf183 hz hb v).trans (le_add_of_nonneg_left (harch v)))
    rw [arch_eq_zero (by simp),add_zero]
    exact hfin v)
  have ht0 : 0 < ρ^t := pow_pos (zero_lt_one.trans hr) _
  have hlow : ρ^t * (ε/4) < M * (rowHeight z+C) := by
    unfold M
    linarith only [hlo,hma,rowHeight_nonneg z,mul_pos ht0 hε]
  apply (not_lt_of_ge (show M * (rowHeight z+C) ≤ ρ^t * (ε/4) from ?_)) hlow
  calc
    _ ≤ M*((flagMass T/2+2+C)*ρ^j) := by
      apply mul_le_mul_of_nonneg_left _ hm
      rw [add_mul]
      exact add_le_add hu (le_mul_of_one_le_right hC (one_le_pow₀ hr.le))
    _ = M*(flagMass T/2+2+C)*ρ^j := (mul_assoc _ _ _).symm
    _ ≤ ρ^K*(ε/4)*ρ^j := mul_le_mul_of_nonneg_right h₀.le (pow_pos (zero_lt_one.trans hr) j).le
    _ = ρ^(j+K)*(ε/4) := by rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le ht) hd.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.over225
