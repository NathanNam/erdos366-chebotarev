import LevelArchEval
import LevelArchSum

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open GainLink.Packet GainLink NumberField Finset Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000

variable {K : Type} [Field K] [NumberField K] {M n j r : ℕ}
  {T : Slots K M} {I J : Type} [Fintype I] [Fintype J]
  (W : Batch T I J (copies r))

variable [IsGalois ℚ K]
open RealLocal

/-- Two product identities on the delivered and displaced profiles suffice for
the full compact cost, with both label orientations and the original target. -/
theorem core (he : Even n) (hj : 0 < j)
    (hd : ∀ (g : Aut K) (u v : Freq),
      (∑ i, (W.delivered i g u.val:ℝ) * W.delivered i g v.val) -
      (∑ i, (W.displaced i g u.val:ℝ) * W.displaced i g v.val) =
      (n+1:ℝ)*((traceSpec u).base n:ℝ)*(traceSpec v).base n +
        Orders.J n/2 * (traceSpec u).a * (traceSpec v).a)
    (hr : ∀ (φ : K →+* ℂ) (g : Aut K) (u v : Freq),
      (∑ i, (W.delivered i g u.val:ℝ) * W.delivered i (partner φ g) v.val) -
      (∑ i, (W.displaced i g u.val:ℝ) * W.displaced i (partner φ g) v.val) =
      (n+1:ℝ)*((traceSpec u).base n:ℝ)*(traceSpec v).base n -
        (Orders.J n/2 + LevelClip.total 1 1 n j) * (traceSpec u).a * (traceSpec v).a) :
    W.coreCost n = (Module.finrank ℚ K:ℝ) * LevelClip.scheduleCharge n j := by
  let slot : ℕ → Freq := fun m => ⟨grid.z m,grid_pos m⟩
  have h₁ (g : Aut K) : form W g g = central n := by
    funext l m
    rw [form_apply]
    refine (hd g (slot l) (slot m)).trans ?_
    simp only [slot,traceSpec,Spec.base,central,factor,outer,tValues,aValues,scaleAt,
      LevelClip.weight,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  have h₂ (φ : K →+* ℂ) (g : Aut K) : form W g (partner φ g) = opposing n j := by
    funext l m
    rw [form_apply]
    refine (hr φ g (slot l) (slot m)).trans ?_
    simp only [slot,traceSpec,Spec.base,opposing,factor,outer,tValues,aValues,scaleAt,
      LevelClip.weight,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  have hc : (Fintype.card (Aut K):ℝ) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  rw [Batch.coreCost,average]
  simp_rw [h₁,h₂,evaluate he hj]
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul,sum_const,card_univ,nsmul_eq_mul,hc,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')]
  unfold price target
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Arch.core
