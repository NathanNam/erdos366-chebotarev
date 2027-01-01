import ExteriorMass

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

def Apart (M : ℕ) (D : Mesh) (l m : ℕ) : Prop :=
  D.z (l+1) ≤ 192 ∧ (M:ℝ)-1 ≤ D.z m ∨ D.z (m+1) ≤ 192 ∧ (M:ℝ)-1 ≤ D.z l

def integrand (b : Bool) (r t : ℝ) := if b then (r+t)⁻¹ else (t-r)⁻¹

def coeff (b : Bool) (D : Mesh) (l m : ℕ) : ℝ :=
  (∫ t in cellLeft D.z m..cellRight D.z m,
    ∫ r in cellLeft D.z l..cellRight D.z l, integrand b r t) /
      (if b then 4 else 2)

theorem cell_limits (hl : l < D.N) {r : ℝ}
    (hr : r ∈ Set.uIoc (cellLeft D.z l) (cellRight D.z l)) :
    0 < r ∧ (D.z (l+1) ≤ 192 → 1/192 ≤ r) ∧ (384 ≤ D.z l → r ≤ 1/384) := by
  have h := Ends.reciprocals hl
  rw [cellLeft,cellRight,Set.uIoc_of_le h.2.le] at hr
  exact ⟨h.1.trans hr.1,fun he => (one_div_le_one_div_of_le (positive hl) he).trans hr.1.le,
    fun he => hr.2.trans (one_div_le_one_div_of_le (by norm_num) he)⟩

theorem kernel_limit (hM : 385 ≤ (M:ℝ)) (hl : l < D.N) (hm : m < D.N)
    (hs : Apart M D l m) (b : Bool) {r t : ℝ}
    (hr : r ∈ Set.uIoc (cellLeft D.z l) (cellRight D.z l))
    (ht : t ∈ Set.uIoc (cellLeft D.z m) (cellRight D.z m)) :
    ‖integrand b r t‖ ≤ 384 := by
  obtain ⟨hr₀,hr₁,hr₂⟩ := cell_limits hl hr
  obtain ⟨ht₀,ht₁,ht₂⟩ := cell_limits hm ht
  have h : 1/384 ≤ |t-r| ∧ 1/384 ≤ |r+t| := by
    rcases hs with ⟨a,c⟩ | ⟨a,c⟩
    · specialize hr₁ a; specialize ht₂ (by linarith)
      constructor
      · exact (show 1/384 ≤ -(t-r) by linarith).trans (neg_le_abs _)
      · exact (show 1/384 ≤ r+t by linarith).trans (le_abs_self _)
    · specialize ht₁ a; specialize hr₂ (by linarith)
      constructor
      · exact (show 1/384 ≤ t-r by linarith).trans (le_abs_self _)
      · exact (show 1/384 ≤ r+t by linarith).trans (le_abs_self _)
  have z (x : ℝ) (hx : 1/384 ≤ |x|) : ‖x⁻¹‖ ≤ 384 := by
    rw [norm_inv,Real.norm_eq_abs,←one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hx).trans (by norm_num)
  unfold integrand
  split
  · exact z _ h.2
  · exact z _ h.1

theorem coeff_le (hM : 385 ≤ (M:ℝ)) (hl : l < D.N) (hm : m < D.N)
    (hs : Apart M D l m) (b : Bool) :
    coeff b D l m ≤ 192 * width D l * width D m := by
  let f := fun t => ∫ r in cellLeft D.z l..cellRight D.z l, integrand b r t
  have hf (t : ℝ) (ht : t ∈ Set.uIoc (cellLeft D.z m) (cellRight D.z m)) :
      ‖f t‖ ≤ 384 * width D l := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun r => integrand b r t) (fun r hr => kernel_limit hM hl hm hs b hr ht)
    rwa [abs_of_nonneg (show 0 ≤ cellRight D.z l - cellLeft D.z l from width_nn hl)] at he
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hf
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cellRight D.z m - cellLeft D.z m from width_nn hm)] at he
  have hh := (le_abs_self _).trans he
  have hn := mul_nonneg (width_nn hl) (width_nn hm)
  unfold coeff
  split <;> dsimp [width,f] at * <;> linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms kernel_limit
#print axioms coeff_le
