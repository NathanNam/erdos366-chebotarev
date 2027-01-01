import OAI.NumberTheory.Beal.Gauss.PriceAt
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
Prices 1.3, equation (A-scale). Adapted from the private priceScale
in OAI/NumberTheory/Beal/Gauss/PriceAt.lean with t as the multiplier.
No surjectivity assumption on the absolute value is needed.
-/
namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [NumberField K] [Field A]
    {H : ColdPrice A} {i : K →+* A} {v : FinPlace K} {t : ℝ}
    {X : Type} [Finite X]

/-- Dilate the value and shrink the placement by the reciprocal factor. -/
def dilatePrice {w : AbsoluteValue A ℝ} (P : PlanePrice w) (ht : 0 < t) :
    PlanePrice (powAbs w P.ultra ht) where
  val L T := scaleBot t (P.val (L.map (t⁻¹ • ·)) T)
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, powAbs_apply, logBot_pow (w.nonneg _) ht, scaleBot_add]
  mono_kernel hf hi h := by
    apply scaleBot_mono ht.le
    apply P.mono_kernel _ _ h
    · rw [← Layout.map_prod]
      exact hf.map _
    · exact fun j => (powAbs_le_one ..).mp (hi j)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {Y I} _ _ {s L T} hs hL hT := by
    change scaleBot t (P.val (L.map (t⁻¹ • ·)) (∑ j, T j)) = _
    rw [P.direct (hs.image (t⁻¹ • ·)) _, soft_scale _ _ ht,
      width_scale _ (inv_pos.mpr ht).le, mul_inv_cancel_left₀ ht.ne']
    · intro a ha j k x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb j k x y (hr b rfl)
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL

theorem cold_val_div (H : ColdPrice A) (L : Layout Plane X) (T : X → A) (ht : 0 < t) :
    H.val L T = scaleBot t (H.val (L.map (t⁻¹ • ·)) T) := by
  rw [H.hom L T (inv_pos.mpr ht), scaleBot_scaleBot, mul_inv_cancel₀ ht.ne', scaleBot_one]

private theorem unbot_scale (x : WithBot ℝ) :
    (scaleBot t x).unbotD 0 = t * x.unbotD 0 := by
  cases x <;> simp [scaleBot_coe]

theorem cold_real_div (H : ColdPrice A) (L : Layout Plane X) (T : X → A) (ht : 0 < t) :
    H.real L T = t * H.real (L.map (t⁻¹ • ·)) T := by
  rw [FlexPrice.real, cold_val_div H L T ht, unbot_scale, FlexPrice.real]

/-- A single dominated scale-one sample defines samples at every positive scale. -/
def rescale (q : H.Sample i 1 v) (ht : 0 < t) : H.Sample i t v where
  av := powAbs q.av q.price.ultra ht
  price := dilatePrice q.price ht
  av_map x := by rw [powAbs_apply, q.av_map, Real.rpow_one]
  upper {Y} _ L {T} h := by
    rw [cold_val_div H L T ht]
    exact scaleBot_mono ht.le (q.upper (L.map (t⁻¹ • ·)) (T := T)
      (fun j => (powAbs_le_one ..).mp (h j)))

theorem rescale_av (q : H.Sample i 1 v) (ht : 0 < t) (x : A) :
    (rescale q ht).av x = q.av x ^ t :=
  powAbs_apply q.av q.price.ultra ht x

theorem rescale_val (q : H.Sample i 1 v) (ht : 0 < t) (L : Layout Plane X) (T : X → A) :
    (rescale q ht).price.val L T = scaleBot t (q.price.val (L.map (t⁻¹ • ·)) T) := rfl

theorem rescale_real (q : H.Sample i 1 v) (ht : 0 < t) (L : Layout Plane X) (T : X → A) :
    (rescale q ht).price.real L T = t * q.price.real (L.map (t⁻¹ • ·)) T := by
  rw [FlexPrice.real, rescale_val, unbot_scale, FlexPrice.real]

#print axioms dilatePrice
#print axioms cold_val_div
#print axioms cold_real_div
#print axioms rescale
#print axioms rescale_av
#print axioms rescale_val
#print axioms rescale_real

end
end Erdos366.Prices.Laws

