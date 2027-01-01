import T18Step

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

def down (τ : ι → Layer.Slot p E) (i : ι) : Layer.Slot p E :=
  ((τ i).1-1,(τ i).2)

variable (τ : ι → Layer.Slot p E)

omit [NumberField E] in
theorem independent_down (b : ι → Fin m → E) (hb : Independent τ b) :
    Independent (down τ) b := by
  intro i
  let f : {j // down τ j = down τ i} → {j // τ j = τ i} :=
    fun j => ⟨j.val, Prod.ext (sub_left_inj.mp (show (τ j.val).1 - 1 = (τ i).1 - 1 from congrArg Prod.fst j.property))
      (show (down τ j.val).2 = (down τ i).2 from congrArg Prod.snd j.property)⟩
  exact (hb i).comp f fun x y h => Subtype.ext (show (f x).val = (f y).val from congrArg Subtype.val h)

theorem direction_down (i : ι) (x : (prism p).R E) :
    direction (down τ) i (step p E x) = direction τ i x := by
  apply Subtype.ext
  change slotEv (prism p) ((τ i).1-1) (τ i).2 (step p E x) =
    slotEv (prism p) (τ i).1 (τ i).2 x
  rw [slotEv_transport,step_transport,← slotEv_transport]

theorem parameter_down [IsGalois ℚ E] (i : ι) :
    parameter (down τ) i = step p E (parameter τ i) := by
  apply (slotTransport (prism p) E ((τ i).1-1)).injective
  rw [step_transport]
  simp only [parameter,down,slotXi,RingEquiv.apply_symm_apply]

omit [NumberField E] in
theorem discount_down (i : ι) :
    (p.val : ℝ)^(-(down τ i).1) = (p.val:ℝ) * (p.val : ℝ)^(-(τ i).1) := by
  have h : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [show -(down τ i).1 = 1 + -(τ i).1 by simp only [down]; omega, zpow_add₀ h,zpow_one]

end
end Erdos366.Transport
