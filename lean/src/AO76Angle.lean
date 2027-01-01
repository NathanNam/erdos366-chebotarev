import AO76Tap

namespace Erdos366.Splice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open scoped Classical

variable {I J K : Sector} {d : ℝ}

/-- The value paid for a fresh vertical tap of a group of log size l. -/
def price (I : Sector) (d l : ℝ) := I.dot (up d) * l

theorem boundary (h : I.Bisect J K) :
    ∃ a, (K.hi ≤ a ∧ a ≤ J.lo) ∨ (J.hi ≤ a ∧ a ≤ K.lo) := by
  rcases h with h|h
  · exact ⟨J.hi, Or.inr ⟨le_rfl,h.2.1.le⟩⟩
  · exact ⟨K.hi, Or.inl ⟨le_rfl,h.2.1.le⟩⟩

theorem price_split (h : I.Bisect J K) (d l : ℝ) :
    price I d l = price J d l + price K d l := by
  unfold price
  rcases h with h|h
  · rw [h.dot,add_mul]
  · rw [h.dot,add_mul,add_comm]

/-- What we pay for moving a sum to p and copying its K-component
to p, less the value recovered on J. -/
theorem excess (h : I.Bisect J K) (hd : 0 ≤ d) (p : Plane)
    (hp : ∀ s ∈ J, d ≤ temp s p) :
    I.w {up d,p} - I.dot (up d) + (K.w {0,p} - K.dot 0) ≤
      J.dot p - J.dot (up d) + 2 * K.w {0,p} := by
  have hw : I.w {up d,p} = J.w {up d,p} + K.w {up d,p} := by
    rcases h with h|h
    · exact h.w _
    · rw [h.w,add_comm]
  have he : I.dot (up d) = J.dot (up d) + K.dot (up d) := by
    rcases h with h|h
    · exact h.dot _
    · rw [h.dot,add_comm]
  have hj : J.w {up d,p} = J.dot p := by
    rw [Sector.w_pair,Sector.dot]
    exact J.width_congr fun s hs => max_eq_right (by simpa using hp s hs)
  have hk : K.w {up d,p} - K.dot (up d) ≤ K.w {0,p} := by
    rw [Finset.pair_comm,Sector.w_pair_sub]
    apply Sector.w_le_of_forall
    intro s _
    simp only [topTemp_pair,temp_sub,temp_up,temp_zero]
    exact max_le ((sub_le_self _ hd).trans (le_max_right ..)) (le_max_left ..)
  rw [hw,he,hj,Sector.dot_zero]
  linarith

theorem tilt (h : I.Bisect J K) (hd : 0 ≤ d) {l ε : ℝ} (hl : 0 ≤ l) (he : 0 < ε) :
    ∃ p : Plane, (I.w {up d,p} - I.dot (up d))*l + (K.w {0,p} - K.dot 0)*l ≤
      J.dot p*l - price J d l + ε := by
  obtain ⟨a,ha⟩ := boundary h
  let t := 1 + d^2*l/ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨p,_,hp,hw⟩ := CarryCut.site J K a d t ht ha
  rw [Finset.singleton_union,Sector.w_singleton,Sector.dot_zero,sub_zero] at hw
  have hu : d^2*l ≤ t*ε := by
    unfold t
    rw [add_mul,div_mul_cancel₀ _ he.ne']
    linarith
  have hb : 2 * K.w {0,p} * l ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)) hl).trans ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*t)]
    nlinarith [mul_pos ht he]
  refine ⟨p,?_⟩
  unfold price
  linarith only [mul_le_mul_of_nonneg_right (excess h hd p hp) hl, hb]

end
end Erdos366.Splice
