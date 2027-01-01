import BandArchStieltjes

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

theorem cut_mono {φ : ℝ → ℝ} (h : AntitoneOn φ (Set.Ici 192)) {X : ℝ} (hX : 192 ≤ X) :
    Antitone (fun t => φ t - φ (min t X)) := by
  intro x y hxy
  dsimp only
  by_cases hy : y ≤ X
  · simp [min_eq_left hy,min_eq_left (hxy.trans hy)]
  have hy' := (le_of_not_ge hy)
  rw [min_eq_right hy']
  by_cases hx : x ≤ X
  · rw [min_eq_left hx,sub_self]
    exact sub_nonpos.mpr (h hX (hX.trans hy') hy')
  have hx' := le_of_not_ge hx
  rw [min_eq_right hx']
  linarith only [h (hX.trans hx') (hX.trans hy') hxy]

theorem total_window {c : ℕ → ℝ} {φ : ℝ → ℝ} (h : Antitone φ)
    (hc : ∀ i, i < D.N → 0 ≤ c i ∧ c i ≤ 1) :
    φ (D.z D.N) - φ (D.z 0) ≤ total D c φ ∧ total D c φ ≤ 0 := by
  constructor
  · have hsum := sum_range_sub (fun i => φ (D.z i)) D.N
    rw [← hsum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨_,hb⟩ := hc i (mem_range.mp hi)
    exact le_mul_of_le_one_left (sub_nonpos.mpr (h (zlt D (mem_range.mp hi)).le)) hb
  · exact sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hc i (mem_range.mp hi)).1
        (sub_nonpos.mpr (h (zlt D (mem_range.mp hi)).le))

theorem total_tail {φ f : ℝ → ℝ} {c d : ℕ → ℝ} (h : AntitoneOn φ (Set.Ici 192))
    (hD : D.z 0 = 1) (hE : E.z 0 = 1) (hX : 192 ≤ D.z D.N) (hY : D.z D.N ≤ E.z E.N)
    (hc : samplesOn D c f) (hd : samplesOn E d f) (hb : ∀ i, i < E.N → 0 ≤ d i ∧ d i ≤ 1) :
    φ (E.z E.N) - φ (D.z D.N) ≤ total E d φ - total D c φ ∧
      total E d φ ≤ total D c φ := by
  have hw := total_window (cut_mono h hX) hb
  have he : total E d (fun t => φ t - φ (min t (D.z D.N))) =
      total E d φ - total D c φ := by
    rw [compare_total (hD.trans hE.symm) hY hc hd]
    unfold total
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, min_eq_right hY, min_eq_left (show E.z 0 ≤ D.z D.N by rw [hE]; linarith),
      sub_self,sub_zero] at hw
  exact ⟨hw.1,sub_nonpos.mp hw.2⟩

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms total_window
#print axioms total_tail
