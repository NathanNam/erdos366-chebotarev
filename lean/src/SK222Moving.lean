import SK222Nonflag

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
open Erdos366.Skeleton.ShortRows
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem lambdaDet222 (g : Gal(E/ℚ)) : (lambda199 d σ g).det = 1 := by
  change σ (g.symm x)*σ (g.symm d.form.d) - σ (g.symm y)*σ (g.symm d.form.c) = 1
  rw [← map_mul σ, ← map_mul σ, ← map_sub σ, ← map_mul g.symm, ← map_mul g.symm,
    ← map_sub g.symm, d.form.unimodular,map_one,map_one]

omit [IsGalois ℚ E] in
/-- Integral multipliers retain both bounds at an unchanged pole.
Only the poles leaving their old cells require an extra factor. -/
theorem moving222 {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Nat.Primes) (v : PPlace E p.val),
      (T p v).w = 0 → ∀ c : E, v.val.abv c ≤ 1 →
      (∀ m, ShortRows.resonant D (ρ^j) ρ p m →
        ¬ ShortRows.resonant D (ρ^(j+1)) ρ p m →
        v.val.abv c ≤ ((p.val:ℝ) ^ (order221 D m))⁻¹) →
      ∀ z : Row E, (atPlace221 d T D σ (ρ^j) ρ p v).Contains v.val z →
        (atPlace221 d T D σ (ρ^(j+1)) ρ p v).Contains v.val (c • z) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (away199 d D hρ)
  filter_upwards [eventually_ge_atTop N] with j hj
  intro p v hw c hc hpay z hz
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hpos := zero_lt_one.trans hρ
  let g := (frob v.val)⁻¹ * σ
  let Q := lambda199 d σ g
  have hin (k : ℕ) (hk : N ≤ k) (m : ℕ) (hm : ShortRows.resonant D (ρ^k) ρ p m) :
      v.val.abv Q.a ≤ 1 ∧ v.val.abv Q.b ≤ 1 ∧ v.val.abv Q.c ≤ 1 ∧ v.val.abv Q.d ≤ 1 :=
    hN k hk p v m hm (σ * g⁻¹)
  have henter (hi : ∀ i, v.val.abv ((c • z) i) ≤ 1) :
      (atPlace221 d T D σ (ρ^(j+1)) ρ p v).Contains v.val (c • z) := by
    by_cases hnext : ∃ m, ShortRows.resonant D (ρ^(j+1)) ρ p m
    · obtain ⟨m,hm⟩ := hnext
      rw [pole_eq221 d T D σ (pow_pos hpos _) hρ v hw hm]
      exact enter222 v.val Q (a := (order221 D m : ℝ) * Real.log p.val)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p.val))
        (lambdaDet222 d σ g) (hin _ (Nat.le.step hj) m hm) _ hi
    rw [atPlace221,ite_eq_right (not_not.mpr hw),dite_eq_right hnext]
    exact insideStd222 _ _ hi
  by_cases hprev : ∃ m, ShortRows.resonant D (ρ^j) ρ p m
  · obtain ⟨m,hm⟩ := hprev
    rw [pole_eq221 d T D σ (pow_pos hpos _) hρ v hw hm] at hz
    by_cases hm' : ShortRows.resonant D (ρ^(j+1)) ρ p m
    · rw [pole_eq221 d T D σ (pow_pos hpos _) hρ v hw hm']
      exact sameBox222 v.val _ c hc z hz
    apply henter
    refine leave222 v.val Q ((order221 D m : ℝ) * Real.log p.val) (hin j hj m hm)
      c hc ?_ z hz
    rw [Real.exp_nat_mul,Real.exp_log hp]
    exact hpay m hm hm'
  rw [atPlace221,ite_eq_right (not_not.mpr hw),dite_eq_right hprev] at hz
  exact henter (Box.integral_std _ (sameBox222 v.val Box.std c hc z hz))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lambdaDet222
#print axioms Erdos366.Skeleton.Neutral.moving222
