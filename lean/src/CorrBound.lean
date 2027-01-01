import CorrDifference
import CorrVariation
import CorrMod

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

variable {X Y : Profile ℕ} {a b : ℕ} {u R δ : ℝ}
theorem diff_bound (hx : SmallAt X a) (hy : SmallAt Y b)
    (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) (hc : CommonCuts M X Y)
    (hR : 192 ≤ R) (hu : 0 < u) (hd : 0 < δ) (hd' : δ ≤ 1)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (hg0 : ∀ r : ℝ, 0 < r → 0 ≤ g r)
    (he : ∀ r : ℝ, δ ≤ r →
      ‖base (trim R X) (trim R Y) a b u r - base (trim R X) (trim R Y) a b 1 r‖ ≤ g r) :
    |physical (trim R X) (trim R Y) a b u - physical (trim R X) (trim R Y) a b 1| ≤
      δ + ∫ r in Set.Ioi (0:ℝ), g r := by
  have hI : (∫ t in Set.Ioi (0:ℝ), unitCap δ t) = δ := by
    unfold unitCap
    rw [min_eq_right hd',setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
      Set.Ioc_subset_Ioi_self,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_Ioc_of_le hd.le,sub_zero]
  obtain ⟨D,hD,hE⟩ := hc R hR
  have h₁ := corr_table_integrable hD hE ha hb hu
  have h₂ := corr_table_integrable hD hE ha hb zero_lt_one
  have hi : IntegrableOn (unitCap δ) (Set.Ioi (0:ℝ)) := (cap_integrable δ).integrableOn

  have hsum := hi.add hg
  unfold physical
  rw [← integral_sub h₁ h₂, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hsum ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Pi.add_apply]
    rcases le_total r δ with h|h
    · rw [unitCap,min_eq_right hd',Set.indicator_of_mem (show r ∈ Set.Ioc (0:ℝ) δ from ⟨hr,h⟩)]
      exact (one_diff (hx.cut R) (hy.cut R) hu hr).trans (le_add_of_nonneg_right (hg0 r hr))
    · exact (he r h).trans (le_add_of_nonneg_left (by
        unfold unitCap
        simp only [Set.indicator]
        split <;> norm_num))
  · simp only [Pi.add_apply]
    rw [integral_add hi hg,hI]

theorem variation_modulus (hx : SmallAt X a) (hy : SmallAt Y b)
    (ha : a ∈ Ico 1 M) (hb : b ∈ Ico 1 M) (hc : CommonCuts M X Y)
    (hv : Variation Y b) : Modulus X Y a b := by
  obtain ⟨W,C,hm,h0,hC,hg,he⟩ := hv
  refine ⟨1+C,by positivity,?_⟩
  intro R hR u hu hu'
  rcases hu'.eq_or_lt with rfl|h
  · simp
  let δ := Real.sqrt (1-u)
  have hd : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr h)
  have hd' : δ ≤ 1 := by
    have t : 1-u ≤ 1 := by linarith
    simpa only [δ,Real.sqrt_one] using Real.sqrt_le_sqrt t
  obtain ⟨g,hi,hn,heq,hb'⟩ := variation W C hm h0 hC hg u δ hu hu' hd hd'
  refine (diff_bound hx hy ha hb hc hR hu hd hd' g hi hn ?_).trans
    ((add_le_add (le_refl _) hb').trans_eq ?_)
  · intro r hr
    rw [heq r hr]
    exact large_diff W hm hx he hu hu' (hd.trans_le hr)
  · change δ + (1-u)*(C/δ) = (1+C)*δ
    have hsq : δ^2 = 1-u := Real.sq_sqrt (sub_nonneg.mpr hu')
    rw [← hsq]
    field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms diff_bound
#print axioms variation_modulus
