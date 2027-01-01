import AA19Integral

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

theorem linear_band {s : Set ℝ} (hs : IsBand s) :
    IntegrableOn (fun u : ℝ => (1:ℝ) / u) s := by
  obtain ⟨a,ha,hlo⟩ := hs.lower
  obtain ⟨b,hhi⟩ := hs.upper
  have h : ContinuousOn (fun u : ℝ => (1:ℝ) / u) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun _ hu => (ha.trans_le hu.1).ne')
  exact h.integrableOn_Icc.mono_set (fun _ hu => ⟨hlo hu,hhi hu⟩)

/-- Conversion of the linear term to logarithmic measure on a band. -/
theorem linear_measure {s : Set ℝ} (hs : IsBand s) :
    logHaar.real s = ∫ u in s, (1:ℝ) / u := by
  have hi : s ⊆ Ioi (0:ℝ) := fun _ hu => hs.pos hu
  have h : logHaar.real s = ∫ _ in s, (1:ℝ) ∂logHaar := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [h,logHaar_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun r : ℝ => ENNReal.ofReal r⁻¹) (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs.measurable,
    Measure.restrict_restrict hs.measurable,inter_eq_self_of_subset_left hi]
  refine setIntegral_congr_fun hs.measurable ?_
  intro u hu
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hs.pos hu).le),smul_eq_mul,mul_one,one_div]

theorem linear_dilate {s : Set ℝ} (hs : IsBand s) {a : ℝ} (ha : 0 < a) :
    (∫ t in (fun u => a*u) '' s, (1:ℝ) / t) = ∫ u in s, (1:ℝ) / u := by
  rw [← linear_measure (Bands.band_image hs ha),← linear_measure hs,
    Measure.real,Measure.real,logHaar_image_mul ha]

theorem linear_sum {ι : Type} [Fintype ι] (s : ι → Set ℝ)
    (hs : ∀ j, IsBand (s j)) (w : ι → ℝ) :
    let m := fun t => (∑ j, (s j).indicator (fun _ => w j) t) / t
    IntegrableOn m (Ioi 0) ∧ (∫ t in Ioi 0, m t) =
      ∑ j, w j * ∫ t in s j, (1:ℝ) / t := by
  intro m
  have hpos (j) : s j ⊆ Ioi (0:ℝ) := fun _ ht => (hs j).pos ht
  have he : m = fun t => ∑ j, (s j).indicator (fun u => w j * (1/u)) t := by
    funext t
    dsimp only [m]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ht : t ∈ s j <;> simp [ht,div_eq_mul_inv]
  have hi (j) (_ : j ∈ (Finset.univ : Finset ι)) :
      Integrable ((s j).indicator (fun u => w j * (1/u))) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_indicator_iff (hs j).measurable).mpr ?_
    rw [inter_eq_self_of_subset_left (hpos j)]
    exact (linear_band (hs j)).const_mul (w j)
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [setIntegral_indicator (hs j).measurable,inter_eq_self_of_subset_right (hpos j),
    integral_const_mul]

variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)

theorem linear_integrable (q : β → ℕ) :
    IntegrableOn (fun t => mass A q t / t) (Ioi 0) :=
  (linear_sum A.active A.band (fun j => (q j:ℝ))).1

/-- The B mass on the original frequencies, for both padding conventions.
There is no independence hypothesis on rows. -/
theorem linear_mass (hc : ∀ y, MeasurableSet {u | c u = y}) (q : β → ℕ) :
    (∫ t in Ioi 0, mass A q t / t) =
      ∑ i : Cell A pad γ, (∑ z : i.val, (q z.val.2:ℝ)) * ∫ u in piece c i, (1:ℝ) / u := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hb (z : Visit A pad γ) : IsBand (original c z) :=
    Bands.band_image (band_piece hc z.1) (zpow_pos hp z.2.val.1)
  have h := (linear_sum (original c) hb (fun z => (q (label z):ℝ))).2
  simp only [sum_visits A pad c q,Fintype.sum_sigma] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun r : ℝ => (q z.val.2:ℝ) * r)
    (linear_dilate (band_piece hc i) (zpow_pos hp z.val.1))

end
end Erdos366.Cells
