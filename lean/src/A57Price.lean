import A57Kernel
import A57Sensor

namespace Erdos366.Affine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Matrix MvPolynomial Erdos366.Head Erdos366.Chain Erdos366.Edge Erdos366.Hermite Erdos366.Phase Erdos366.Score

open Erdos366.Change Erdos366.Noise Erdos366.Prices.Interp
variable {ι n : Type} [Fintype n] [DecidableEq n]
variable {κ F : Type} [Field F] [NumberField F]
  (e : n → ι) (v : NumberField.FinitePlace F) (x : κ → ℕ → n → F)
  (g : Plan ι n v) (P : MvPolynomial ι (atPlace v))
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {E : Type} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E] (s : F →+* E)
  (d : Option ι → ℝ)

/-- One actual plane price, obtained by restricting the same family as
the absolute value. The comparison below works for every such price. -/
def price (E : Type) [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
    (d : Option ι → ℝ) : PlanePrice (geometric E d) :=
  ((familyAV ι).price d).restrict
    (liftRF ι (IsAlgClosed.lift (R := ℚ) (S := E)).toRingHom) (fun _ => rfl)

/-- Spectral 4488–4492. All spectator indices are preserved, with
arbitrary common coefficients for the assignment sum on both sides.
These can encode other tensor factors and indicators for existing taps. -/
theorem price_bound (b : ℕ) (hm : OneMap e v x g P s d b)
    {S U Ω : Type} [Fintype U] [Fintype Ω]
    (p : FlexPrice S (geometric E d))
    (L : OAI.NumberTheory.Transcendence.Tensor.Layout S U) (H : S)
    (i : Ω → κ) (w : Ω → ℕ → n → E) (u : Ω → n → E) (c : U → Ω → RF ι E) :
    p.val (L.prod (.atom H (n → Fin (b^2))))
      (Function.uncurry fun a => ∑ j, c a j •
        (insertPoly ∘ entries e v x g s (i j) (w j) (u j) P b)) ≤
    p.val (L.prod (.atom H (n → Fin (Fintype.card n * (b^2-1)+1))))
      (Function.uncurry fun a => ∑ j, c a j •
        (fun k => ∏ r, sensor e v x g s (i j) (w j) (u j) r ^ (k r).val)) := by
  obtain ⟨T,ht,he⟩ := hm
  apply kernel_bound p L H T ht
  intro a
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul,he]

end
end Erdos366.Affine
