import PlanIdentity

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {X Y : Profile ℕ}

/-- Absolute integrability of the other critical-line integrand follows almost
everywhere on the same actual weight. It does not give prime-side convergence. -/
theorem contact_integrable (hx : Ready M X) (hy : Ready M Y) (cx : Controlled M X)
    (cy : Controlled M Y) (hc : CommonCuts M X Y) (χ : DirichletCharacter ℂ M) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    Integrable (fun ξ => primeSymbol χ.primitiveCharacter ξ * componentWeight χ X Y ξ) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  apply (character_identity hx hy cx cy hc χ).1.neg.congr
  filter_upwards [ae_cancel χ.primitiveCharacter_isPrimitive] with ξ h
  simp only [Pi.neg_apply,h,neg_mul,neg_neg]

theorem contact_of_pair {D : ℕ → Mesh} {x y : ℕ → Profile ℕ}
    (ha : ArchTransfer (M:=M) D x y X Y)
    (h : Tendsto (fun n => tablePair M (D n) (x n) (y n)) atTop (𝓝 0)) :
    ContactTransfer (M:=M) D x y X Y := by
  unfold ArchTransfer at ha
  have k := h.sub ha
  rw [zero_sub,← eq_neg_of_add_eq_zero_right (on_components (M:=M) X Y)] at k
  refine k.congr' (Eventually.of_forall fun n => ?_)
  simp only [pieces,add_sub_cancel_left]

theorem two_contact_iff (hl : 193 < M) (hm : M.Prime) :
    OnTwo M (ContactTransfer (M:=M)) ↔ TwoPulseAt M := by
  have ha := arch_both.1 M hl hm
  refine ⟨two_of_transforms ha, ?_⟩
  intro h X D ht hL h0 h1 d hd e he
  exact contact_of_pair (ha X D ht hL h0 h1 d hd e he) (h X D ht hL h0 h1 d hd e he)

theorem fixed_contact_iff (hl : 193 < M) (hm : M.Prime) :
    OnTest M (ContactTransfer (M:=M)) ↔ FixedTestAt M := by
  have ha := arch_both.2 M hl hm
  refine ⟨test_of_transforms ha, ?_⟩
  intro h X D ht hL h0 h1 d hd s hg hs
  exact contact_of_pair (ha X D ht hL h0 h1 d hd s hg hs) (h X D ht hL h0 h1 d hd s hg hs)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms contact_integrable
#print axioms contact_of_pair
#print axioms two_contact_iff
#print axioms fixed_contact_iff
