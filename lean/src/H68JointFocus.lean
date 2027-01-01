import H68Joint

namespace Erdos366.Raise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type} {A : ∀ i, Env (X i)}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {I : Sector} {θ : ℝ} {R₀ R₁ Rm : Read L A}

variable {J : Sector} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem mix_le {x y T : ℝ} (hθ : θ ∈ Icc 0 1)
    (hx : x ≤ T) (hy : y ≤ T) : mix θ x y ≤ T := by
  calc
    mix θ x y ≤ (1-θ)*T + θ*T := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hy hθ.1)
    _ = T := by ring

/-- The fixed mask restores a inside J and c outside. Downward shifts
lower the outside tap, so this identity works for every pair of floors. -/
theorem focused_restore (h : J ≤ I) (P : Probe L J Y) (a c : ℝ)
    {x T : ℝ} (hx : x ≤ T) :
    ((P.shift (up (x-T)) ⊔ Probe.tap (up a)).focus I (up c)) =
      (P.focus I (up c)).shift (up (x-T)) ⊔ Probe.mask J (up c) (up a) := by
  apply Probe.eq_of_res h
  · rw [Probe.res_focus _ _ h,Probe.res_sup _ _ h,Probe.res_shift _ _ h,
      Probe.res_focus _ _ h,Probe.res_mask _ _ h]
  · intro K hk ha
    rw [Probe.res_focus_apart _ _ h hk ha,Probe.res_sup _ _ hk,Probe.res_shift _ _ hk,
      Probe.res_focus_apart _ _ h hk ha,Probe.res_mask_apart _ _ h hk ha,Probe.shift_tap]
    exact (sup_eq_right.mpr (Probe.tap_mono fun r _ => by
      rw [temp_add,temp_up,temp_up]
      exact add_le_of_nonpos_right (sub_nonpos.mpr hx))).symm

/-- The three reads use the same ambient typed argument. Their fixed
floor mask allows piecewise restoration on both parts of the sector. -/
theorem focused (h : J ≤ I) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (P : Probe L J Y) (a c T x y θ : ℝ)
    (hθ : θ ∈ Icc 0 1) (hx : x ≤ T) (hy : y ≤ T) :
    Joint θ (((P.shift (up (x-T)) ⊔ Probe.tap (up a)).focus I (up c)).read f : Read L A)
      (((P.shift (up (y-T)) ⊔ Probe.tap (up a)).focus I (up c)).read f)
      (((P.shift (up (mix θ x y-T)) ⊔ Probe.tap (up a)).focus I (up c)).read f) := by
  rw [focused_restore h P a c hx,focused_restore h P a c hy,
    focused_restore h P a c (mix_le hθ hx hy)]
  apply Joint.move hf (P.focus I (up c)) (Probe.mask J (up c) (up a))
  rw [← up_mul,← up_mul,← up_add,mix]
  congr 1
  ring

end
end Erdos366.Raise
