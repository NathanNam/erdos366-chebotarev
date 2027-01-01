import ProgChar
import ProgResponse
import ProgTest

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem mangoldt_pulse (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {b : ℕ} (hb : b ∈ Ico 1 M) {v : ℝ} (hv : 0 < v) :
    mangoldtResponse M (fullPulse d) b v = H d b v := by
  obtain ⟨D,h,hR,_⟩ := two_pulse_mesh hl d d (by linarith : 192 ≤ 192+v)
  have he : v < D.z D.N := by rw [hR]; linarith
  rw [← full_response hm hl h d hb hv he]
  symm
  refine mesh_supported M h ((Nat.floor_le hv.le).trans_lt he) _ ?_
  intro q hq
  have hp := hv.trans ((Nat.floor_lt hv.le).mp hq)
  have hz (a : ℕ) : tableSample (fullPulse d) (v/q) a = 0 := by
    rw [tableSample,(small_pulse d a).2 _ (div_pos hv hp)
      ((div_lt_one hp).mpr ((Nat.floor_lt hv.le).mp hq)),Nat.cast_zero]
  simp only [column,avg,hz,sum_const_zero,zero_div,ite_self]

theorem coeff_weighted (χ : DirichletCharacter ℂ M) (s : Finset ℕ) (F : ℕ → ℕ → ℝ) :
    coeff χ (fun b => ∑ q ∈ s, Λ q * F q b) =
      ∑ q ∈ s, (Λ q:ℂ) * coeff χ (F q) := by
  simp only [coeff,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm (s:=Ico 1 M)]
  congr 1
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro b _
  ring

def convolution (χ : DirichletCharacter ℂ M) (Y : Profile ℕ) (v : ℝ) :=
  ∑ q ∈ range (⌊v⌋₊+1), (Λ q:ℂ) * χ.primitiveCharacter (q : ZMod χ.conductor) *
    coeff χ (tableSample Y (v/q))

theorem mangoldt_coeff [NeZero M] (hm : M.Prime) (χ : DirichletCharacter ℂ M)
    (Y : Profile ℕ) (v : ℝ) :
    coeff χ (fun b => mangoldtResponse M Y b v) = convolution χ Y v := by
  unfold mangoldtResponse convolution
  rw [coeff_weighted χ _ (fun q b => column M q b (tableSample Y (v/q)))]
  apply sum_congr rfl
  intro q _
  rw [column_coeff hm χ q,mul_assoc]

theorem progression_coeff [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (d : Pulse M) {v : ℝ} (hv : 0 < v) :
    coeff χ (fun b => H d b v) = convolution χ (fullPulse d) v := by
  rw [← mangoldt_coeff hm]
  unfold coeff
  congr 1
  apply sum_congr rfl
  intro b hb
  simp only [mangoldt_pulse hm hl d hb hv]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mangoldt_pulse
#print axioms coeff_weighted
#print axioms convolution
#print axioms mangoldt_coeff
#print axioms progression_coeff
