import AbelBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {f g : ℂ → ℂ} {C : ℝ}

theorem tempered_bound
    (h : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 9/8 → 1 ≤ |z.im| → ‖f z‖ ≤ C) :
    tempered f := by
  exact ⟨C,0,fun z h1 h2 h3 => by simpa using h z h1 h2 h3⟩

theorem tempered_const (c : ℂ) : tempered (fun _ => c) :=
  tempered_bound (C:=‖c‖) (fun _ _ _ _ => le_rfl)

theorem tempered_linear
    (h : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 9/8 → 1 ≤ |z.im| → ‖f z‖ ≤ C * (1 + ‖z‖)) :
    tempered f := by
  refine ⟨|C| * 4,1,fun z ha hb ht => ?_⟩
  have hl := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at hl
  rw [pow_one,mul_assoc]
  exact (h z ha hb ht).trans (mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _))

theorem tempered_id : tempered (fun z => z) :=
  tempered_linear (C:=1) (fun z _ _ _ => by linarith)

theorem tempered.mul (h : tempered f) (h' : tempered g) : tempered (fun z => f z * g z) := by
  obtain ⟨C,k,hk⟩ := h
  obtain ⟨D,l,hl⟩ := h'
  refine ⟨C*D,k+l,fun z a b t => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hk z a b t) (hl z a b t) (norm_nonneg _) ((norm_nonneg _).trans (hk z a b t))

theorem tempered.add (h : tempered f) (h' : tempered g) : tempered (fun z => f z + g z) := by
  obtain ⟨C,k,hk⟩ := h
  obtain ⟨D,l,hl⟩ := h'
  refine ⟨|C| + |D|,k+l,fun z a b t => ?_⟩
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hk z a b t).trans ?_) ((hl z a b t).trans ?_))
  · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ t (Nat.le_add_right _ _))
      (by positivity) (abs_nonneg _)
  · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ t (Nat.le_add_left _ _))
      (by positivity) (abs_nonneg _)

theorem tempered.sub (h : tempered f) (h' : tempered g) : tempered (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((tempered_const (-1)).mul h')

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms tempered_bound
#print axioms tempered_const
#print axioms tempered_linear
#print axioms tempered_id
#print axioms tempered.mul
#print axioms tempered.add
#print axioms tempered.sub
