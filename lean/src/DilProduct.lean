import DilEdgeDecay
import DilShift

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M]

structure ProductData (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (K : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ K strip
  right : ∀ z : ℂ, 1 < z.re → z.re < 3/2 →
    K z / (z-1)^2 = rightProduct χ d s z
  left : ∀ᵐ t : ℝ, K (center t) / (center t - 1)^2 = leftFactor χ d s t
  growth : tempered K

theorem ProductData.weight {χ : DirichletCharacter ℂ M} {d : Pulse M}
    {s : ℕ → ℝ → Prop} {K : ℂ → ℂ} (h : ProductData χ d s K)
    {η : ℝ} (he : 0 < η) : StripData χ d s η (smoothed K η) where
  hol := by
    have ha : Differentiable ℂ (fun z : ℂ => Complex.exp ((η:ℂ)*z^2)) := by fun_prop
    exact ha.differentiableOn.mul h.hol
  right := fun z h1 h2 => by rw [smoothed,mul_div_assoc,h.right z h1 h2]
  left := by
    filter_upwards [h.left] with t ht
    rw [smoothed,mul_div_assoc,ht]
  top := edge_limit h.growth he tendsto_abs_atTop_atTop
  bottom := edge_limit h.growth he tendsto_abs_atBot_atTop

def ProductExtension (M : ℕ) [NeZero M] : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    ∀ χ : DirichletCharacter ℂ M, ∃ K, ProductData χ d s K

theorem fixed_of_product (hm : M.Prime) (hl : 2 < M) (h : ProductExtension M) :
    FixedIdentity M := by
  apply fixed_of_strip hm hl
  intro d s hg
  filter_upwards [self_mem_nhdsWithin] with η hη
  intro χ
  obtain ⟨K,hK⟩ := h d s hg χ
  exact ⟨_,hK.weight hη⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms ProductData
#print axioms ProductData.weight
#print axioms ProductExtension
#print axioms fixed_of_product
