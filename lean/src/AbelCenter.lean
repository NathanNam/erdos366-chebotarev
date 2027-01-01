import AbelConj
import AbelBound
import AbelLower

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate
variable {f : ℝ → ℂ} {K : ℂ}

def poleWave (f : ℝ → ℂ) (K : ℂ) (z : ℂ) :=
  (z-1)*regPart f K z - conj K

theorem reg_at (h : MeansTo f K) (t : ℝ)
    (hi : MellinConvergent (clipped f) (-(center t))) :
    regPart f K (center t) =
      conj (mellin (clipped f) (-(center t))) - conj K/(1-center t) := by
  have ha := fluct_mellin (K:=K) hi
  have hr : 0 < (1-center t).re := by norm_num [center]
  have hn : (2:ℂ)-center t ≠ 0 := by
    intro hh
    have h' := congrArg Complex.re hh
    norm_num [center] at h'
  have hf : MellinConvergent (fluct f K) (-(1-center t)) := by
    rw [neg_sub]
    exact ha.1
  have he := (lower_mellin hr hf (fun x _ => h.local_int x)).2
  rw [show (1:ℂ)-center t+1 = 2-center t by ring,neg_sub,neg_sub,ha.2] at he
  rw [regPart,he,mul_div_cancel₀ _ hn]

theorem pole_at (h : MeansTo f K) (t : ℝ)
    (hi : MellinConvergent (clipped f) (-(center t))) :
    poleWave f K (center t) = (center t - 1) * conj (mellin (clipped f) (-(center t))) := by
  have h0 : (1:ℂ)-center t ≠ 0 := by
    intro hh
    have h' := congrArg Complex.re hh
    norm_num [center] at h'
  rw [poleWave,reg_at h t hi,show center t - 1 = -(1-center t) by ring]
  field_simp
  ring

theorem pole_good (h : MeansTo f K) :
    DifferentiableOn ℂ (poleWave f K) strip ∧ tempered (poleWave f K) := by
  obtain ⟨hd,ht⟩ := reg_part_good h
  exact ⟨((differentiableOn_id.sub (differentiableOn_const 1)).mul hd).sub
    (differentiableOn_const (conj K)),
    (((tempered_id.sub (tempered_const 1)).mul ht).sub (tempered_const (conj K)))⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms poleWave
#print axioms reg_at
#print axioms pole_at
#print axioms pole_good
