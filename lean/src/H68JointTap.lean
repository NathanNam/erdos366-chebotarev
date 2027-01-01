import H68JointFocus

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

theorem mix_ge {x y a : ℝ} (hθ : θ ∈ Icc 0 1)
    (hx : a ≤ x) (hy : a ≤ y) : a ≤ mix θ x y := by
  calc
    a = (1-θ)*a + θ*a := by ring
    _ ≤ mix θ x y := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hy hθ.1)

theorem restore_tap (T : ℝ) {a x : ℝ} (hx : a ≤ x) :
    ((Probe.tap (up T) : Probe L J Y).shift (up (x-T)) ⊔ Probe.tap (up a)) =
      Probe.tap (up x) := by
  rw [Probe.shift_tap,← up_add,add_sub_cancel]
  exact sup_eq_left.mpr (Probe.tap_mono (by simp [hx]))

/-- Additional taps may also vary on a proper subsector, with a fixed
ambient floor on its exterior. -/
theorem focused_extra (h : J ≤ I) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (c x y θ : ℝ) (hθ : θ ∈ Icc 0 1) :
    Joint θ ((Probe.mask (I := I) J (up c) (up x)).read f : Read L A)
      ((Probe.mask (I := I) J (up c) (up y)).read f)
      ((Probe.mask (I := I) J (up c) (up (mix θ x y))).read f) := by
  have hp := focused h hf (Probe.tap (up (max x y)) : Probe L J Y) (min x y) c
    (max x y) x y θ hθ (le_max_left ..) (le_max_right ..)
  rw [restore_tap _ (min_le_left x y),restore_tap _ (min_le_right x y),
    restore_tap _ (mix_ge hθ (min_le_left x y) (min_le_right x y))] at hp
  exact hp

end
end Erdos366.Raise
