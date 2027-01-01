import SK303Rotate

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
open scoped BigOperators
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- Exact fraction of conjugates sending the reference point to g's image. -/
def share305 (x y : E) (g φ : Gal(E/ℚ)) : ℝ :=
  𝔼 r : Gal(E/ℚ), if g x * (r*φ*r⁻¹) y = g y * (r*φ*r⁻¹) x then (1 : ℝ) else 0

omit [IsGalois ℚ E] in
theorem avg305 {w : Place E → ℝ} {m : ℝ} (hw : HasMean w m) :
    HasMean (fun v : Place E => 𝔼 r : Gal(E/ℚ), w (r • v)) m := by
  have h := hasMean_sum (s := Finset.univ) (m := fun _ : Gal(E/ℚ) => m)
    (f := fun r : Gal(E/ℚ) => fun v => w (r • v)) (fun r _ => rotated240 r hw)
  have ht := h.const_mul (Fintype.card (Gal(E/ℚ)) : ℝ)⁻¹
  have he : (Fintype.card (Gal(E/ℚ)) : ℝ)⁻¹ * (∑ _r : Gal(E/ℚ), m) = m := by
    simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using
      (Fintype.expect_const (ι := Gal(E/ℚ)) m)
  rw [he] at ht
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using ht

omit [IsGalois ℚ E] in
theorem local305 (g : Gal(E/ℚ)) (s ρ : ℝ) (v : FinPlace E)
    (hc : (∃ m, ShortRows.resonant D s ρ v.resPrime m) →
      ∀ r : Gal(E/ℚ), frob (r • v) = r * frob v * r⁻¹) :
    (𝔼 r : Gal(E/ℚ), part223 x y (g x) (g y) D s ρ (r • Place.fin v)) =
      share305 x y g (frob v) * total223 D s ρ (.fin v) := by
  have eq (r : Gal(E/ℚ)) : total223 D s ρ (.fin (r • v)) = total223 D s ρ (.fin v) := by
    simp only [total223,scalarCost183,FinPlace.resPrime_smul]
  by_cases h : ∃ m, ShortRows.resonant D s ρ v.resPrime m
  · rw [share305,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      div_mul_eq_mul_div,Finset.sum_mul]
    refine congrArg (· / _) (Finset.sum_congr rfl fun r _ => ?_)
    simp only [Place.smul_fin,part223,hc h,eq,ite_mul,one_mul,zero_mul]
  have ht : total223 D s ρ (.fin v) = 0 := by
    simp only [total223,scalarCost183,constQ200,dite_eq_right h,Nat.cast_zero,zero_mul]
  simp only [Place.smul_fin,part223,eq,ht,ite_self,mul_zero,Fintype.expect_const]

/-- A class-count bound on the entire matching contribution. -/
theorem matching305 (g : Gal(E/ℚ)) {ρ C : ℝ} (hr : 1 < ρ)
    (hb : ∀ φ, share305 x y g φ ≤ C) :
    ∀ᶠ j : ℕ in atTop, matching223 x y (g x) (g y) D (ρ^j) ρ ≤
      C * ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ cellPrimes183 D (ρ^j) ρ m, Real.log p.val := by
  filter_upwards [resonant303 (E := E) D hr] with j hc
  refine (avg305 (partMean223 x y (g x) (g y) D (ρ^j) ρ)).le
    ((constMean200 E D (order221 D) (pow_pos (zero_lt_one.trans hr) j) hr).const_mul C) ?_
  rintro (v | v)
  · change (𝔼 r : Gal(E/ℚ), part223 x y (g x) (g y) D (ρ^j) ρ (r • Place.inf v)) ≤ C * 0
    simp only [Place.smul_inf,part223,Fintype.expect_const,mul_zero,le_refl]
  rw [local305 D g (ρ^j) ρ v (hc v)]
  apply mul_le_mul_of_nonneg_right (hb _)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- A direction under excess must carry a strict supermajority
in a conjugacy class, at the threshold dictated by the flag. -/
theorem pressure305 (hn : 0 < n) (he : Even n) (hT : Wdata x y T) (hD : partition d D)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ),
      ρ^j*(2/3 + flagMass T/2 + ε/8) < matching223 x y (g x) (g y) D (ρ^j) ρ →
      ∃ φ, 1/2 + 3 * flagMass T / 8 < share305 x y g φ := by
  let C := 1/2 + 3 * flagMass T / 8
  have hC : 0 < C := by unfold C; linarith [flagMass_nonneg hT]
  refine eventually_all.mpr fun g => ?_
  by_cases hc : ∃ φ, C < share305 x y g φ
  · exact Eventually.of_forall fun _ _ => hc
  push Not at hc
  filter_upwards [matching305 D g hr hc,
    upper223 d D hn he hD hr (show 0 < ε/8/C by positivity)] with j hj hu
  intro h
  have hm := hj.trans (mul_le_mul_of_nonneg_left hu hC.le)
  have h₀ : C * (ρ^j * (4/3 + ε/8/C)) = ρ^j * (2/3 + flagMass T/2 + ε/8) := by
    rw [mul_left_comm C, mul_add, mul_div_cancel₀ _ hC.ne']
    unfold C
    ring
  exact False.elim (h.not_ge (hm.trans h₀.le))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.share305
#print axioms Erdos366.Skeleton.Neutral.avg305
#print axioms Erdos366.Skeleton.Neutral.local305
#print axioms Erdos366.Skeleton.Neutral.matching305
#print axioms Erdos366.Skeleton.Neutral.pressure305
