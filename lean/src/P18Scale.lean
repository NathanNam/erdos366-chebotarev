import P18Slots
import JetSplice
import JetRefineCyclic

/-! Spectral 6.18(a), lines 7798–7800. Compute the cyclic filtration of
the integral pivot quotient with signed shift. The valuation used here
is normalized by ord(p) = 1. -/
namespace Erdos366.Layer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Global366.SymStep
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63
open OAI.NumberTheory.Transcendence.Arith.Local
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type}

/-- Refine a cyclic module whose annihilator threshold is attained under
a signed shift. This is the signed version of Jet.refine_scaled. -/
theorem signed_refine (F : Fontaine p)
    (M : Type) [AddCommGroup M] [Module F.A M] (g : M)
    (s : ℤ) {z : ℂ_[p]} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hgen : ∀ x : M, ∃ a ∈ F.T, a • g = x)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • g = 0 ↔ ‖evalA F s a‖ ≤ ‖z‖))
    (hp : ∀ b ∈ F.T, evalA F s b = (p.val : ℂ_[p]) → (p.val : F.A) • g = b • g) :
    Refined F M (1 / (p.val:ℝ)^s * ord p z) := by
  obtain ⟨b,hb,hb0,hbe,hpos,_⟩ := prime_lift F s
  obtain ⟨t,ht,hte⟩ := lift_value F s z hz1
  have ht0 : t ≠ 0 := by
    intro h
    exact hz (hte.symm.trans (by rw [h,map_zero]))
  have tv : 1 / (p.val:ℝ)^s * ord p z = ord p (F.θ t) := by
    rw [← hte,shift_order F s ht,one_div,inv_mul_cancel_left₀ (scale_pos p s).ne']
  rw [tv]
  refine refine_cyclic F M g hgen ?_ ⟨t,ht,ht0,rfl⟩ b hb hb0 hpos (hp b hb hbe)
  intro a ha ha0
  rw [hkill a ha ha0,← hte]
  exact eval_le F s ha ha0 ht ht0

/-- The valuation quotient carries the S-action through its actual
evaluation at the indicated slot, restricted to A by the inclusion. -/
theorem scaled_layer (τ : ι → Slot p E) (i : ι) (z : OC p) (hz : z ≠ 0) :
    letI : Module ((prism p).R E) (OC p ⧸ Ideal.span ({z} : Set (OC p))) :=
      Module.compHom _ (direction τ i)
    RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (OC p ⧸ Ideal.span ({z} : Set (OC p))) (1 / (p.val:ℝ)^(τ i).1 * ord p z) := by
  let F := prism p
  let Z := Ideal.span ({z} : Set (OC p))
  let up := algebraMap F.A (F.R E)
  let _ : Module (F.R E) (OC p ⧸ Z) := Module.compHom _ (direction τ i)
  let _ : Module F.A (OC p ⧸ Z) := Module.compHom _ up
  let g : OC p ⧸ Z := Z.mkQ 1
  let act := (direction τ i).comp up
  have he (a : F.A) : (act a : ℂ_[p]) = evalA F (τ i).1 a :=
    slotEv_incl F (τ i).1 (τ i).2 a
  have hg (a : F.A) : a • g = Z.mkQ (act a) := by
    change act a • Z.mkQ 1 = Z.mkQ (act a)
    rw [← map_smul,smul_eq_mul,mul_one]
  have hz' : (z : ℂ_[p]) ≠ 0 := fun h => hz (Subtype.ext h)
  refine signed_refine F (OC p ⧸ Z) g (τ i).1 hz' z.property ?_ ?_ ?_
  · intro y
    obtain ⟨x,rfl⟩ := Z.mkQ_surjective y
    obtain ⟨a,ha,hx⟩ := lift_value F (τ i).1 x x.property
    exact ⟨a,ha,(hg a).trans (congrArg Z.mkQ (Subtype.ext ((he a).trans hx)))⟩
  · intro a _ _
    rw [hg,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Ideal.mem_span_singleton,
      dvd_iff_norm_le,← he]
    rfl
  · intro b _ hb
    rw [hg,hg]
    apply congrArg Z.mkQ
    apply Subtype.ext
    rw [he,he,hb,map_natCast]

end
end Erdos366.Layer
