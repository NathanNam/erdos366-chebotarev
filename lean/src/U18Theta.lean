import U18Lift
import U18Witt

namespace Erdos366.Embedding
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag Erdos366.Transport
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

open OAI.NumberTheory.Transcendence.Arith.Local

/-- Equality on all Teichmüller lifts suffices for bounded ring maps. -/
theorem theta_ext (f h : (prism p).A →+* ℂ_[p]) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hh : ∀ x, ‖h x‖ ≤ 1) (he : ∀ z, f (bracket p z) = h (bracket p z))
    (x : (prism p).A) : f x = h x := by
  have close (n : ℕ) (y : (prism p).A) :
      ‖f y - h y‖ ≤ ‖(p.val:ℂ_[p])‖ ^ n * 2 := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero,one_mul]
      exact (norm_sub_le _ _).trans (by linarith only [hf y,hh y])
    | succ n ih =>
      have hd : (p.val : (prism p).A) ∣ y - bracket p (reduction p y) := by
        rw [← Ideal.mem_span_singleton,← ker_reduction,RingHom.mem_ker,map_sub,
          reduction_bracket,sub_self]
      obtain ⟨z,hz⟩ := hd
      have hy : f y - h y = (p.val:ℂ_[p]) * (f z - h z) := by
        rw [sub_eq_iff_eq_add.mp hz,map_add,map_add,map_mul,map_mul,map_natCast,map_natCast,he]
        ring
      rw [hy,norm_mul,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih z) (norm_nonneg _)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one p ℂ_[p])).mul_const (2:ℝ)
  have h0 := ge_of_tendsto' ht (fun n => close n x)
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

variable (g : Motion p)

theorem theta_aut (x : (prism p).A) :
    (prism p).θ (liftWitt p (tiltAut g) x) = g.σ ((prism p).θ x) := by
  refine theta_ext ((prism p).θ.comp (liftWitt p (tiltAut g)).toRingHom)
    (g.σ.toRingHom.comp (prism p).θ) (fun _ => (prism p).norm_le _)
    (fun z => (g.iso _).trans_le ((prism p).norm_le z)) ?_ x
  intro z
  change (prism p).θ (liftWitt p (tiltAut g) (bracket p z)) = g.σ ((prism p).θ (bracket p z))
  rw [lift_bracket,theta_bracket,theta_bracket,untilt_aut]
  rfl

theorem signed_aut (s : ℤ) (x : (prism p).A) :
    signedFrob (prism p) s (liftWitt p (tiltAut g) x) =
      liftWitt p (tiltAut g) (signedFrob (prism p) s x) := by
  unfold signedFrob
  split
  · exact lift_frob _ _ _ _
  apply ((prism p).frob (-s).toNat).injective
  rw [RingEquiv.apply_symm_apply,lift_frob,RingEquiv.apply_symm_apply]

end
end Erdos366.Embedding
