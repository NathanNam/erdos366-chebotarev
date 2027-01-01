import A212End
import A212Restriction

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

theorem scaled_log {x L δ : ℝ} {n : ℕ} (hx : 0 < x) (hL : 0 < L) (hn : 0 < n)
    (h : L / n * log x ≤ δ / 2) : x ≤ exp (n * (δ / (2 * L))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.log_le_iff_le_exp hx]
  apply (mul_le_mul_iff_right₀ (div_pos hL hn')).mp
  refine h.trans_eq ?_
  field_simp

/-- The four scalar estimates used in the proof of Prices 2.11.
At any finite place the same choice controls the actual field norm
of every multiplier, using the rational prime below the place. -/
theorem multipliers {B T : Finset (Place K)} (hd : Disjoint B T)
    {R δ L : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ P : Finset Nat.Primes,
      (∀ w : FinPlace K, Place.fin w ∈ B ∪ T → w.resPrime ∉ P) ∧
      ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (z : Place K → 𝓞 K) (c : Place K → K),
        0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
        (∀ v ∈ B, c v = (z v : K) / (m : K)) ∧
        ∀ v ∈ B, c v ≠ 0 ∧
        (∀ w ∈ B, w.abv ((if v = w then 1 else 0) - c v) ≤ exp (-R * n)) ∧
        (∀ w ∈ T, w.abv (c v) ≤ exp (-R * n)) ∧
        (∀ w : FinPlace K, w.resPrime ∈ P → w.abv (c v) ≤ exp (n * (δ / (2 * L)))) ∧
        (∀ w : FinPlace K, w.resPrime ∉ P → w.abv (c v) ≤ 1) := by
  obtain ⟨P,hP,h⟩ := lemma_2_12 B T hR hδ hL
  refine ⟨P,hP,?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  obtain ⟨m,z,c,hm,hs,hz,he,haux⟩ := hn
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine ⟨m,z,c,hm,hs,fun v hv => (hz v hv).2,fun v hv => ?_⟩
  obtain ⟨hne,hc⟩ := hz v hv
  refine ⟨hc.symm ▸ div_ne_zero hne hmK, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← w.abv.map_neg, neg_sub]
    exact he v hv w (Finset.mem_union_left _ hw)
  · intro w hw
    have hne' : v ≠ w := fun e => Finset.disjoint_left.mp hd hv (e.symm ▸ hw)
    simpa only [ite_eq_right hne', sub_zero] using he v hv w (Finset.mem_union_right _ hw)
  · intro w hw
    have hx := w.abv.pos (div_ne_zero one_ne_zero hmK)
    rw [restrict_inv] at hx
    rw [hc]
    exact (ratio_bound w m (z v)).trans (scaled_log hx hL hn' (haux _ hw))
  · intro w hw
    rw [hc, map_div₀, unit_of_avoids w (fun h => hw (hs _ h)), div_one]
    exact w.abv_le_one _

end
end Erdos366.Prices.Approx
