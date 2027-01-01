import AbelTemper
import AbelUnique

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr DirichletCharacter
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {M : ℕ}

theorem grid_mellin_center (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop) (t : ℝ) :
    mellin (gridCoeff χ s) (-(center t)) = componentMellin χ (tableBit s) t := by
  rw [← neg_mellin]
  simp only [gridCoeff,componentMellin,coeff,tableSample,Complex.ofReal_natCast]

theorem grid_tempered (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) :
    tempered (fun z => mellin (gridCoeff χ s) (-z)) := by
  obtain ⟨C,hC⟩ := test_mellin_decay χ hg
  refine tempered_bound (C:=|C|) (fun z h₁ _ h₃ => ?_)
  exact (hC z h₁ h₃).trans
    ((div_le_div_of_nonneg_right (le_abs_self C) (zero_le_one.trans h₃)).trans
      (div_le_self (abs_nonneg C) h₃))

variable [NeZero M]

/-- The two conjugate multipliers sum to twice the real archimedean symbol. -/
theorem mult_conjugate_sum (χ : DirichletCharacter ℂ M) [NeZero χ.conductor] :
    ∀ᵐ t : ℝ, 2 * (archSymbol χ.primitiveCharacter t : ℂ) =
      mult χ t + conj (mult χ t) := by
  filter_upwards [L_ae χ.primitiveCharacter] with t ht
  have he := critical_cancel χ.primitiveCharacter_isPrimitive t ht
  unfold primeSymbol at he
  apply Complex.ext <;> simp [mult]
  linarith

/-- Form the numerator using only holomorphic factors. On the critical line
the conjugate contribution cancels, leaving the desired multiplier. Continue
after multiplying by the primitive L-function, with no division at its zeros. -/
theorem assemble_product (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) [NeZero χ.conductor] (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) (A J E : ℂ → ℂ)
    (ha : DifferentiableOn ℂ A strip) (ta : tempered A)
    (va : ∀ t : ℝ, A (center t) = (center t - 1) * (2 * (archSymbol χ.primitiveCharacter t:ℂ)))
    (hj : DifferentiableOn ℂ J strip) (tj : tempered J)
    (vj : ∀ t : ℝ, J (center t) = (center t-1) * conj (componentMellin χ (fullPulse d) t))
    (rj : ∀ z : ℂ, 1 < z.re → z.re < 3/2 → J z = (z-1)*reflected (pulseShift χ d) z)
    (he : DifferentiableOn ℂ E strip) (te : tempered E)
    (ve : ∀ t : ℝ, E (center t) = (center t - 1) * conj (errMellin χ d t)) :
    ∃ K, ProductData χ d s K := by
  let G := fun z : ℂ => mellin (gridCoeff χ s) (-z)
  let K := fun z : ℂ => G z * (A z*J z - (z-1)*E z)
  let W := fun z : ℂ => (z-1)*G z*J z
  have hG : DifferentiableOn ℂ G strip := fun z _ =>
    (grid_analytic χ s hg z).differentiableAt.differentiableWithinAt
  have hz : DifferentiableOn ℂ (fun z => z - 1) strip :=
    differentiableOn_id.sub (differentiableOn_const 1)
  have hK : DifferentiableOn ℂ K strip := hG.mul ((ha.mul hj).sub (hz.mul he))
  have hW : DifferentiableOn ℂ W strip := (hz.mul hG).mul hj
  have hline : ∀ᵐ t : ℝ, K (center t) = mult χ t * W (center t) := by
    filter_upwards [mult_conjugate_sum χ,err_symbol hm hl χ d] with t hc hs
    unfold K W
    rw [va,vj,ve,hc,hs,map_mul]
    ring
  refine ⟨K,hK,?_,?_,(grid_tempered χ s hg).mul
    ((ta.mul tj).sub ((tempered_id.sub (tempered_const 1)).mul te))⟩
  · intro z h₁ h₂
    have hn : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at h₁)
    have h := strip_propagate χ.primitiveCharacter hK hW hline h₁ h₂
    rw [h,rightProduct]
    unfold W G
    rw [rj z h₁ h₂]
    field_simp
  · filter_upwards [hline] with t ht
    have hn : center t - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      have h' := congrArg Complex.re h
      norm_num [center] at h'
    rw [ht,leftFactor]
    unfold W G
    rw [vj,grid_mellin_center]
    field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms grid_mellin_center
#print axioms grid_tempered
#print axioms mult_conjugate_sum
#print axioms assemble_product
