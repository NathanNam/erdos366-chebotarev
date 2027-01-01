import P13End

namespace Erdos366.Prices.Laws

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The perspective of the scale-one price, restricted to positive
scales. The definition on all of ℝ is only for the convexity API. -/
theorem perspective_on_ray (f : (Plane → Plane) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t => t * f (t⁻¹ • ·)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v hv a b ha hb hab
  let t := a * u + b * v
  have ht : 0 < t := (convex_Ioi (0 : ℝ) (𝕜 := ℝ)) hu hv ha hb hab
  change 0 < u at hu
  change 0 < v at hv
  have hs : a * u / t + b * v / t = 1 := by
    rw [← add_div]
    exact div_self ht.ne'
  have hc := hf.2 (Set.mem_univ (fun x : Plane => u⁻¹ • x))
    (Set.mem_univ (fun x : Plane => v⁻¹ • x))
    (div_nonneg (mul_nonneg ha hu.le) ht.le)
    (div_nonneg (mul_nonneg hb hv.le) ht.le) hs
  have hp : (a * u / t) • (fun x : Plane => u⁻¹ • x) +
      (b * v / t) • (fun x : Plane => v⁻¹ • x) = (fun x => t⁻¹ • x) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_smul, ← add_smul]
    congr 1
    field_simp
    exact hab
  rw [hp, smul_eq_mul, smul_eq_mul] at hc
  change t * f (t⁻¹ • ·) ≤ a * (u * f (u⁻¹ • ·)) + b * (v * f (v⁻¹ • ·))
  refine (mul_le_mul_of_nonneg_left hc ht.le).trans_eq ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc t, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
  ring

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ}

/-- Prices 2.2. We keep the original scale-one pair fixed as t varies. -/
def priceLoss (G : Functional circleWidth (trivAV A)) (T : Test A)
    (q : LocalPair A v 1) (t : ℝ) : ℝ :=
  (G.val T.sites T.entries).unbotD 0 -
    t * q.price.real (T.sites.map (t⁻¹ • ·)) T.entries

theorem priceLoss_eq (G : Functional circleWidth (trivAV A)) (T : Test A)
    (q : LocalPair A v 1) {t : ℝ} (ht : 0 < t) :
    priceLoss G T q t = gap G T (changeScale ht q) := by
  unfold priceLoss
  rw [← changeScale_real q ht]
  rfl

theorem loss_concave (G : Functional circleWidth (trivAV A)) (T : Test A)
    (q : LocalPair A v 1) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (priceLoss G T q) := by
  have hc := perspective_on_ray _ (joint q.price Flat.Cap.width_pair T.sites T.entries)
  exact (concaveOn_const _ (convex_Ioi _)).sub hc

end
end Erdos366.Prices.Laws
