import TailConvScale

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem conv_term {a : ℕ → ℂ} (ha : a 0 = 0) (f : ℝ → ℂ) (s : ℂ)
    (n : ℕ) {v : ℝ} (hv : 0 < v) :
    LSeries.term a s n * scaleKernel (fun x : ℝ => (x:ℂ)^(-s-1) • f x) n v =
      (v:ℂ)^(-s-1) • (a n * f (v/n)) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [ha]
  have hp : 0 < (n:ℝ) := by positivity
  have hp' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (v:ℂ)^(-s-1) = (n:ℂ)^(-s-1) * ((↑(v/n:ℝ)):ℂ)^(-s-1) := by
    have e := Complex.mul_cpow_ofReal_nonneg hp.le (div_pos hv hp).le (-s-1)
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hp.ne',Complex.ofReal_natCast] at e
    exact e
  rw [LSeries.term_def₀ ha, scaleKernel,inv_mul_eq_div,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,smul_eq_mul,smul_eq_mul,he,
    Complex.cpow_sub _ _ hp',Complex.cpow_one]
  ring

theorem conv_series {a : ℕ → ℂ} (ha : a 0 = 0) (f : ℝ → ℂ)
    (off : ∀ t : ℝ, 0 < t → t < 1 → f t = 0)
    (s : ℂ) {v : ℝ} (hv : 0 < v) :
    (∑' n, LSeries.term a s n * scaleKernel (fun x : ℝ => (x:ℂ)^(-s-1) • f x) n v) =
    (v:ℂ)^(-s-1) • (∑ n ∈ range (⌊v⌋₊+1), a n * f (v/n)) := by
  simp_rw [conv_term ha f s _ hv]
  rw [tsum_eq_sum (s:=range (⌊v⌋₊+1)),smul_sum]
  intro n hn
  have hx := (Nat.floor_lt hv.le).mp (Nat.succ_le_iff.mp (le_of_not_gt (mt mem_range.mpr hn)))
  have hp := hv.trans hx
  rw [off _ (div_pos hv hp) ((div_lt_one hp).mpr hx),mul_zero,smul_zero]

/-- Multiplicative convolution against any absolutely summable L-series,
for a Mellin-convergent profile supported at frequencies at least one. -/
theorem LSeries_mellin {a : ℕ → ℂ} (ha : a 0 = 0) {f g : ℝ → ℂ}
    (off : ∀ t : ℝ, 0 < t → t < 1 → f t = 0)
    (hg : ∀ v : ℝ, 0 < v → g v = ∑ n ∈ range (⌊v⌋₊+1), a n * f (v/n))
    {s : ℂ} (hs : LSeriesSummable a s) (hf : MellinConvergent f (-s)) :
    MellinConvergent g (-s) ∧ mellin g (-s) = LSeries a s * mellin f (-s) := by
  have he : Set.EqOn
      (fun v => ∑' n, LSeries.term a s n * scaleKernel (fun x : ℝ => (x:ℂ)^(-s-1) • f x) n v)
      (fun v : ℝ => (v:ℂ)^(-s-1) • g v) (Set.Ioi 0) := by
    intro v hv
    exact (conv_series ha f off s hv).trans (congrArg (_ • ·) (hg v hv).symm)
  obtain ⟨hi,hm⟩ := scaled_LSeries hs hf
  exact ⟨hi.congr_fun he measurableSet_Ioi,(setIntegral_congr_fun measurableSet_Ioi he).symm.trans hm⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms conv_term
#print axioms conv_series
#print axioms LSeries_mellin
