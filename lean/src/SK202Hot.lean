import SK201Sheet
import SK201InverseForward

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


open WindowPrice Profile Spectral NeutralSubstitution

omit [IsGalois ℚ E] in
/-- The same integral reading can be expressed in the conjugated flag
coordinates. Only the entries of the flag are conjugated, not a. -/
theorem hotSignal202 {I : Type} [Fintype I]
    (Q : Sheet201 E I) (u : I) (σ : Gal(E/ℚ)) (X : I → 𝓞 E)
    (F : I → I → 𝓞 E) (a : I → E)
    (hχ : ∀ l, Q.χ u l = ∑ i, a i * σ (F i l : E)) :
    ((∑ l, Q.num u l * (σ • X l) : 𝓞 E) : E) =
      (Q.den u : E) * ∑ i, a i * ((σ • (∑ l, F i l * X l) : 𝓞 E) : E) := by
  let Y (l : I) : E := (σ • X l : 𝓞 E)
  calc
    _ = (Q.den u : E) * ∑ l, Q.χ u l * Y l := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      exact (congrArg (· * Y l) (Q.eqn u l)).trans (mul_assoc _ _ _)
    _ = (Q.den u : E) * ∑ l, ∑ i, a i * (σ (F i l : E) * Y l) := by
      simp_rw [hχ, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine congrArg ((Q.den u : E) * ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [← Finset.mul_sum]
      apply congrArg (a i * ·)
      change (∑ l, σ (F i l : E) * Y l) = σ ((∑ l, F i l * X l : 𝓞 E) : E)
      rw [RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact ((congrArg σ (map_mul (algebraMap (𝓞 E) E) (F i l) (X l))).trans
        (map_mul σ _ _)).symm

/-- Nonnegative weights use the lower endpoint and negative weights
use the upper endpoint. This bounds the entire scaled band. -/
theorem hotBand202 (D : Band) {κ s ρ w z : ℝ}
    (hk : 0 < κ) (hlo : D.lo = κ*s) (hhi : D.hi = κ*(ρ*s))
    (hz : z ≤ s * min w (ρ*w)) {r : ℝ} (hr : r ∈ D) :
    κ*z ≤ w*r := by
  have h : κ*z ≤ κ*s * min w (ρ*w) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hz hk.le
  have hs : 0 ≤ κ*s := hlo ▸ D.pos.le
  rw [mul_comm w r]
  rcases le_total 0 w with hw | hw
  · apply h.trans
    apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hs).trans
    exact mul_le_mul_of_nonneg_right (hlo ▸ hr.1) hw
  · apply h.trans
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hs).trans
    rw [show κ*s*(ρ*w) = D.hi*w by rw [hhi]; ring]
    exact mul_le_mul_of_nonpos_right hr.2.le hw

omit [IsGalois ℚ E] in
/-- Positive-scale comparison at a flagged place, for a short row in
any block. The target uses exactly the clearing denominator in Q. -/
theorem hot202 {I : Type} [Fintype I] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {W : World Z.series} {c : Cut} (D : Band)
    {s ρ top : ℝ} (hk : 0 < κ) (hlo : D.lo = κ*s) (hhi : D.hi = κ*(ρ*s))
    (Q : Sheet201 E I) (u : I) (σ : Gal(E/ℚ))
    (X : I → W.Val (fun _ => 𝓞 E)) (F : I → I → 𝓞 E) (w : I → ℝ) (a : I → E)
    (hx : ∀ i, W.HasTapMod c (top + w i) 0 (fun j ω => ∑ l, F i l * X l j ω))
    (hχ : ∀ l, Q.χ u l = ∑ i, a i * σ (F i l : E))
    (ha : ∀ i, v.abv (a i) ≤ Real.exp (s * min (w i) (ρ * w i))) :
    Z.RealizesProfile W c (D.lid 0 top (κ * -Real.log (v.abv (Q.den u : E))))
      (fun j ω => ∑ l, Q.num u l * (σ • X l j ω)) := by
  refine forward201 (D := D) (t := top) (Q.den u) _
    (fun i => σ • (fun j ω => ∑ l, F i l * X l j ω)) a
    (fun i => D.up 0 (top + w i)) (fun _ => D.window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hx i)) _) ?_ ?_
  · exact fun j ω => hotSignal202 Q u σ (fun l => X l j ω) F a hχ
  intro i hi r hr
  rw [D.up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (D.pos.le.trans hr.1))
  rw [add_mul]
  exact add_le_add le_rfl (hotBand202 D hk hlo hhi
    ((Real.log_le_iff_le_exp (v.abv.pos hi)).mpr (ha i)) hr)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hotSignal202
#print axioms Erdos366.Skeleton.Neutral.hotBand202
#print axioms Erdos366.Skeleton.Neutral.hot202
