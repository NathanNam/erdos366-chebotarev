import OrientEnergy
import ComponentOrbit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

variable (T : Slots K M)

/-- Complex conjugation takes the positive label to its additive negative. -/
theorem Slots.partner_label (φ : K →+* ℂ) (g : Aut K) :
    T.label (partner φ g) = M - T.label g := by
  have hp := T.pos g
  have hl := T.lt g
  apply T.orderM.pow_inj (T.lt _) (by omega)
  rw [← T.act,partner_root T.prime.pos T.orderM.pow_eq_one,T.act,
    pow_sub₀ _ (T.orderM.ne_zero T.prime.ne_zero) hl.le,T.orderM.pow_eq_one]
  simp

theorem Slots.distinct (φ : K →+* ℂ) (g : Aut K) :
    T.label (partner φ g) ≠ T.label g := by
  have hl := T.lt g
  obtain ⟨n,hn⟩ := T.prime.odd_of_ne_two (by have := T.large; omega)
  rw [T.partner_label]
  omega

def Slots.sample (q : Prof K) (a : ℕ) (u : ℝ) : ℝ :=
  q (Function.invFun T.label a) u

omit [IsGalois ℚ K] in
theorem Slots.sample_at {q : Prof K} (hq : LabelProfile T q) (g : Aut K) (u : ℝ) :
    T.sample q (T.label g) u = q g u :=
  hq u _ _ (Function.invFun_eq (f := T.label) ⟨g,rfl⟩)

theorem Slots.sample_neg {q : Prof K} (hq : LabelProfile T q)
    (φ : K →+* ℂ) (g : Aut K) (u : ℝ) :
    T.sample q (M - T.label g) u = q (partner φ g) u := by
  rw [← T.partner_label φ,T.sample_at hq]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Slots.partner_label
#print axioms Slots.distinct
#print axioms Slots.sample_at
#print axioms Slots.sample_neg
