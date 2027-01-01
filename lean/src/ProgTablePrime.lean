import ProgTable

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

theorem diagonal_off (h : D.z 0 = 1) (hx : TableStep M D X) (Y : Profile ℕ)
    {v : ℝ} (hv : 0 < v) (ho : v ∉ Set.Ico (1:ℝ) (D.z D.N)) :
    diagonal M X Y v = 0 := by
  rw [← h] at ho
  have hz (a : ℕ) (ha : a ∈ Ico 1 M) : (X a v:ℝ) = 0 := by
    rw [(hx a ha).off_grid () _ hv ho,Nat.cast_zero]
  simp only [diagonal,avg,tableSample,sum_eq_zero hz,
    sum_eq_zero (s:=Ico 1 M) (f:=fun a => (X a v:ℝ) * (Y a v:ℝ))
      (fun a ha => mul_eq_zero_of_left (hz a ha) _), zero_div, zero_mul, sub_zero, mul_zero]

/-- The zero-shift mass over the mesh is twice the covariance already
included in the archimedean term. -/
theorem diagonal_cov (h : D.z 0 = 1) (hx : TableStep M D X) (Y : Profile ℕ) :
    (∫ v in Set.Ico (1:ℝ) (D.z D.N), diagonal M X Y v / v^2) = 2 * covPart M X Y := by
  have he : (∫ v in Set.Ioi (0:ℝ), diagonal M X Y v / v^2) =
      ∫ v in Set.Ico (1:ℝ) (D.z D.N), diagonal M X Y v / v^2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hv => zero_lt_one.trans_le hv.1) ?_
    rintro v ⟨hv,ho⟩
    exact show diagonal M X Y v / v^2 = 0 by rw [diagonal_off h hx Y hv ho,zero_div]
  rw [← he]
  simp only [diagonal,mul_div_assoc (Real.log M)]
  rw [integral_const_mul, covPart]
  ring

theorem prime_formula_integrable (hm : M.Prime) (hx : TableStep M D X) (hy : TableStep M D Y) :
    IntegrableOn (fun v => (oriented M D X Y v + oriented M D Y X v) / v^2)
      (Set.Ico (1:ℝ) (D.z D.N)) := by
  simp only [add_div]
  exact (oriented_int hm hx hy).add (oriented_int hm hy hx)

/-- On the prime side the two positive orientations both use the
uncorrected response. -/
theorem prime_formula (hm : M.Prime) (h : D.z 0 = 1) (hx : TableStep M D X)
    (hy : TableStep M D Y) :
    primePart M D X Y = ((tableB M X * tableR M Y + tableB M Y * tableR M X) -
      (∫ v in Set.Ico (1:ℝ) (D.z D.N), (oriented M D X Y v + oriented M D Y X v) / v^2)) / 2 := by
  rw [primePart,table_formula hm h hx hy]
  simp only [sub_div]
  rw [integral_sub (prime_formula_integrable hm hx hy) (diagonal_int hx hy),diagonal_cov h hx Y]
  ring

#check prime_formula

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms diagonal_off
#print axioms diagonal_cov
#print axioms prime_formula_integrable
#print axioms prime_formula
