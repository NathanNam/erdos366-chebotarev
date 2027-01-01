import PlanSpace
import PlanL2
import PlanShift

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M a b : ℕ} {X Y : Profile ℕ}

def shiftPair (F G : ℝ → ℂ) (t ξ : ℝ) : ℂ :=
  conj (F ξ) * (phase t ξ * G ξ) / ((2*Real.pi:ℝ):ℂ)

theorem translate {f g F G : ℝ → ℂ}
    (hf : Integrable f ∧ MemLp f 2 volume) (hg : Integrable g ∧ MemLp g 2 volume)
    (hF : ∀ ξ, F ξ = 𝓕 f (ξ/(2*Real.pi))) (hG : ∀ ξ, G ξ = 𝓕 g (ξ/(2*Real.pi)))
    (t : ℝ) : Integrable (shiftPair F G t) ∧
      (∫ w, conj (f w) * g (w-t)) = ∫ ξ, shiftPair F G t ξ := by
  have mp := sub_mp t
  have h := plancherel_pair hf.1 hf.2 (mp.integrable_comp_of_integrable hg.1)
    (hg.2.comp_measurePreserving mp)
  have he := rescale_freq h.1
  have eq : shiftPair F G t =
      fun ξ : ℝ => conj (𝓕 f (ξ/(2*Real.pi))) *
        𝓕 (g ∘ (fun w => w-t)) (ξ/(2*Real.pi)) / ((2*Real.pi:ℝ):ℂ) := by
    funext ξ
    rw [shiftPair,hF,hG]
    unfold Function.comp
    rw [shift_rad]
  rw [eq]
  exact ⟨he.1,h.2.trans he.2⟩

def axisM (X : Profile ℕ) (a : ℕ) (ξ : ℝ) := 𝓕 (axisC X a) (ξ/(2*Real.pi))

theorem label_pair (hx : Ready M X) (hy : Ready M Y) (ha : a ∈ Ico 1 M)
    (hb : b ∈ Ico 1 M) (t : ℝ) :
    Integrable (shiftPair (axisM X a) (axisM Y b) t) ∧
    physical X Y a b (Real.exp (-t)) =
      Real.exp (-t/2) * (∫ ξ, shiftPair (axisM X a) (axisM Y b) t ξ).re := by
  have h := translate (hx.axes ha) (hy.axes hb) (F := axisM X a) (G := axisM Y b)
    (fun _ => rfl) (fun _ => rfl) t
  refine ⟨h.1, ?_⟩
  rw [← h.2, physical_axis]
  simp_rw [axisC, Complex.conj_ofReal, ← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms shiftPair
#print axioms translate
#print axioms axisM
#print axioms label_pair
