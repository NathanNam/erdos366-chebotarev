import NullLimit
import EnergyWindow
import EnergyWindowStable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

/-! Quadratic identities on natural-valued step profiles. -/
theorem stepPlus {a b : Profile G} (ha : H.Step a) (hb : H.Step b) : H.Step (a+b) := by
  refine ⟨H.positive,H.increasing,?_,?_⟩
  · intro g i hi t ht
    simp only [Pi.add_apply,ha.on_cell g i hi t ht,hb.on_cell g i hi t ht]
  · intro g t ht hn
    simp only [Pi.add_apply,ha.off_grid g t ht hn,hb.off_grid g t ht hn,add_zero]

theorem stepNil (H : Mesh) : H.Step (0 : Profile G) := by
  exact ⟨H.positive,H.increasing,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

structure Quad (H : Mesh) (f : Profile G → ℝ) : Prop where
  twice : ∀ a, H.Step a → f (a+a) = 4 * f a
  triple : ∀ a b c, H.Step a → H.Step b → H.Step c →
    f (a+b+c) + f a + f b + f c = f (a+b) + f (a+c) + f (b+c)

variable {f g : Profile G → ℝ}
theorem Quad.add (hf : Quad H f) (hg : Quad H g) : Quad H (fun a => f a + g a) := by
  constructor
  · intro a ha
    rw [hf.twice a ha,hg.twice a ha]
    ring
  · intro a b c ha hb hc
    linarith only [hf.triple a b c ha hb hc,hg.triple a b c ha hb hc]

theorem Quad.scale (d : ℝ) (hf : Quad H f) : Quad H (fun a => d * f a) := by
  constructor
  · intro a ha
    rw [hf.twice a ha]
    ring
  · intro a b c ha hb hc
    rw [← mul_add,← mul_add,← mul_add,hf.triple a b c ha hb hc,mul_add,mul_add]

theorem Quad.sub (hf : Quad H f) (hg : Quad H g) : Quad H (fun a => f a - g a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (Quad.scale (-1) hg)

theorem Quad.div (hf : Quad H f) (d : ℝ) : Quad H (fun a => f a / d) := by
  simpa only [div_eq_inv_mul] using Quad.scale d⁻¹ hf

theorem Quad.prod (hf : ∀ a b, H.Step a → H.Step b → f (a+b) = f a + f b)
    (hg : ∀ a b, H.Step a → H.Step b → g (a+b) = g a + g b) :
    Quad H (fun a => f a * g a) := by
  constructor
  · intro a ha
    rw [hf a a ha ha,hg a a ha ha]
    ring
  · intro a b c ha hb hc
    rw [hf _ _ (stepPlus ha hb) hc,hg _ _ (stepPlus ha hb) hc,
      hf a b ha hb,hg a b ha hb,hf a c ha hc,hg a c ha hc,hf b c hb hc,hg b c hb hc]
    ring

theorem Quad.sum {ι : Type} (s : Finset ι) {f : Profile G → ι → ℝ}
    (h : ∀ i ∈ s, Quad H (fun a => f a i)) : Quad H (fun a => ∑ i ∈ s, f a i) := by
  constructor
  · intro a ha
    exact (sum_congr rfl (fun i hi => (h i hi).twice a ha)).trans (mul_sum ..).symm
  · intro a b c ha hb hc
    simp only [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => (h i hi).triple a b c ha hb hc)

theorem Quad.int {μ : Measure ℝ} {f : Profile G → ℝ → ℝ}
    (hi : ∀ a, H.Step a → Integrable (f a) μ)
    (h : ∀ t, Quad H (fun a => f a t)) : Quad H (fun a => ∫ t, f a t ∂μ) := by
  constructor
  · intro a ha
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => (h u).twice a ha)
  · intro a b c ha hb hc
    have hi₃ := hi _ (stepPlus (stepPlus ha hb) hc)
    erw [← integral_add hi₃ (hi _ ha),
        ← integral_add (hi₃.add (hi _ ha)) (hi _ hb),
        ← integral_add ((hi₃.add (hi _ ha)).add (hi _ hb)) (hi _ hc),
        ← integral_add (hi _ (stepPlus ha hb)) (hi _ (stepPlus ha hc)),
        ← integral_add ((hi _ (stepPlus ha hb)).add (hi _ (stepPlus ha hc))) (hi _ (stepPlus hb hc))]
    exact integral_congr_ae (Eventually.of_forall fun u => (h u).triple a b c ha hb hc)

theorem Quad.series {ι : Type} {f : Profile G → ι → ℝ}
    (hi : ∀ a, H.Step a → Summable (f a))
    (h : ∀ i, Quad H (fun a => f a i)) : Quad H (fun a => ∑' i, f a i) := by
  constructor
  · intro a ha
    exact (tsum_congr fun i => (h i).twice a ha).trans (tsum_mul_left)
  · intro a b c ha hb hc
    have hi₃ := hi _ (stepPlus (stepPlus ha hb) hc)
    rw [← hi₃.tsum_add (hi _ ha),
        ← (hi₃.add (hi _ ha)).tsum_add (hi _ hb),
        ← ((hi₃.add (hi _ ha)).add (hi _ hb)).tsum_add (hi _ hc),
        ← (hi _ (stepPlus ha hb)).tsum_add (hi _ (stepPlus ha hc)),
        ← ((hi _ (stepPlus ha hb)).add (hi _ (stepPlus ha hc))).tsum_add (hi _ (stepPlus hb hc))]
    exact tsum_congr fun i => (h i).triple a b c ha hb hc

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Quad.series
#print axioms Quad.int
#print axioms Quad.prod
