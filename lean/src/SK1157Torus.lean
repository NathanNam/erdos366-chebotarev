import SK1157Sample
import OAI.NumberTheory.Beal.PowerPrice.Torus

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {K F X A J : Type} [Field K] [Field F] {I : A → Type}
    [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X]
    (R : Rig F X I) (σ : F →+* ℂ)

omit [Fintype A] [Fintype X] [Nonempty X] in
theorem flip1157 (z w : Var X I → ℂ) (a : A) (i : I a)
    (hf : sig w a i = -sig z a i) (he : ∀ j, j ≠ i → sig w a j = sig z a j)
    (x : X) (hu : ‖σ (R.coeff a i x)‖ = 1) :
    ‖sig z a i‖ ≤ ‖R.signal σ (sig z) a x‖ ∨
    ‖sig z a i‖ ≤ ‖R.signal σ (sig w) a x‖ := by
  have hh : R.signal σ (sig z) a x - R.signal σ (sig w) a x =
      2 * (sig z a i * σ (R.coeff a i x)) := by
    unfold Rig.signal
    rw [← sum_sub_distrib, sum_eq_single i]
    · rw [hf]; ring
    · intro j _ hj
      rw [he j hj,sub_self]
    · simp
  have hb := norm_sub_le (R.signal σ (sig z) a x) (R.signal σ (sig w) a x)
  rw [hh,norm_mul,norm_mul,hu,mul_one] at hb
  norm_num at hb
  by_contra! h
  linarith only [h.1,h.2,hb]

theorem torusPoint1157 (x : X) (z : Var X I → ℂ) (u : ℝ)
    (h : ∀ k : ∀ a, R.trial.idx a,
        (∏ a, ‖MvPolynomial.eval₂Hom σ z (R.trial.coeff a (k a) x)‖) ≤ exp u)
    (a : A) (k : Fin (Nat.card X)) :
    ‖mark z a k‖ * ‖R.signal σ (sig z) a x‖ ^ k.val ≤ exp u := by
  let t : A → Fin (Nat.card X) := fun j => if j = a then k else ⟨0,Nat.card_pos⟩
  specialize h t
  change (∏ j : A, ‖MvPolynomial.eval₂Hom σ z
    (R.trial.coeff j (t j) x)‖) ≤ _ at h
  rw [prod_eq_single a] at h
  · simpa only [t,ite_true,R.trial_eval,norm_mul,norm_pow] using h
  · intro j _ hj
    simp [t,hj,R.trial_eval,PowerPrice.mark]
  · simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flip1157
#print axioms Erdos366.Skeleton.Neutral.torusPoint1157
