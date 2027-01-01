import Charges

namespace Erdos366.CarryCut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor Erdos366.Carry

/-- Spectral 9210–9242 in the finite cone model. Both additional taps,
on the same assignment space, in their actual order above the supplied floor.
This starts after the splice and does not pay for the splice itself. -/
theorem two_taps {Y S H : ℝ} (hY : 0 ≤ Y) (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∃ r : ℕ, Real.exp (Y+S) ≤ (modulus r : ℝ) ∧ (modulus r : ℝ) ≤ 2*Real.exp (Y+S) ∧
    (∀ y : ZMod (modulus r), ((center y).natAbs : ℝ) ≤ Real.exp (Y+S)) ∧
    ∃ t : ℝ, 0 < t ∧
    (∀ k : ℕ, k * Real.log (modulus r) * (H^2 / (4*t)) ≤ k*H*S*Real.exp (-S)) ∧
    ∀ (J K : Sector) (a : ℝ), (K.hi ≤ a ∧ a ≤ J.lo) ∨ (J.hi ≤ a ∧ a ≤ K.lo) →
      ∃ P : Plane, temp a P = H ∧ (∀ s ∈ J, H ≤ temp s P) ∧
      K.w ({0} ∪ {P}) - K.w {0} ≤ H^2/(4*t) ∧
      ∀ {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
        (x : X → ι → ℤ), (∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) →
      ∀ {L : PriceModel} {I : Sector} {A : Env (X × Fresh ι r)}
        {b : Body L (X × Fresh ι r)},
        b.Sep → J ≤ I → A.Typed I (old x r) → A.Typed J witness → A.Typed K discarded →
        b + Body.tap L 0 (old x r) ≤ b → b + Body.tap L 0 witness ≤ b →
        b + Body.tap L 0 discarded ≤ b →
        let k := (Fintype.card ι : ℝ)
        let b₁ := b + Body.tap L P discarded
        let b₂ := b₁ + Body.tap L (up H) (vector r x)
        0 ≤ b₁.cost A - b.cost A ∧ b₁.cost A - b.cost A ≤ k*H*S*Real.exp (-S) ∧
        0 ≤ b₂.cost A - b₁.cost A ∧ b₂.cost A - b₁.cost A ≤ 3*k*H*S*Real.exp (-S) ∧
        0 ≤ b₂.cost A - b.cost A ∧ b₂.cost A - b.cost A ≤ 4*k*H*S*Real.exp (-S) := by
  obtain ⟨r,hm,hu,t,ht,hg,hy,h⟩ := cut_parameters hH hS hY
  refine ⟨r,hm,hu,hy,t,ht,hg,?_⟩
  intro J K a adj
  obtain ⟨P,hp,hj,hw⟩ := site J K a H t ht adj
  refine ⟨P,hp,hj,hw,?_⟩
  intro ι X _ _ _ _ x hx L I A b hb hJ hX hY' hZ hx0 hy0 hz0
  obtain ⟨hz₁,hz₂⟩ := discard_cost hb hZ hz0 P hw
  have hz := hz₂.trans (hg (Fintype.card ι))
  obtain ⟨hc₁,hc₂⟩ := (h x hx).2.2.2 (hb.add_right (Body.tap L P discarded)) hJ hX hY'
    (retain hx0 _) (retain hy0 _)
  refine ⟨hz₁,hz,hc₁,hc₂,?_,?_⟩
  · exact sub_nonneg.mpr ((sub_nonneg.mp hz₁).trans (sub_nonneg.mp hc₁))
  · rw [show (4:ℝ)*Fintype.card ι*H*S*Real.exp (-S) =
       3*Fintype.card ι*H*S*Real.exp (-S) + Fintype.card ι*H*S*Real.exp (-S) by ring]
    exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add hc₂ hz)

end
end Erdos366.CarryCut
