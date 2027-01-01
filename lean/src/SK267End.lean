import SK267Upper
import SK266End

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


open WindowPrice
open scoped BigOperators
variable (p : Plan d G) (a : Fin p.A) (c : Alphabet d)
omit [IsGalois ℚ E]
set_option maxHeartbeats 9000000

variable (sys : WindowPrice.System E) (pr : Finset Nat.Primes) (l : ℕ)
    {Q : Type} [AddCommGroup Q] [Finite Q]
    (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E)
    (f : Q →+ (Fin (batch G) → ModO E (modulus pr l)))

/-- Two-sided packet estimate. The quotient input is only at the
ceiling, whereas the output derivation is at the requested depth. -/
theorem isolated267 (hf : Function.Surjective f)
    (hq : ∀ x b, f (q x) b = modO (modulus pr l) (x b))
    (D₀ ε δ : ℝ)
    (hsize : Real.log (Nat.card Q) =
      (batch G:ℝ) * Module.finrank ℚ E * residual267 d p a c D₀)
    (hs : sys.C.cost (tapped d p a c) +
        (capWindows d p p.κ₀ p.pos (now d p c) + capWindows d p 1 one_pos (p.old a)) * batch G +
        p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
        (batch G:ℝ) * p.out.mass * ε ≤ sys.C.cost (paid266 d p a c q code))
    (he : entropy267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
      p.out.mass * (Module.finrank ℚ E * residual267 d p a c D₀ + δ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((G:ℝ)^250))
    (hV : ∀ Z : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 t a c).read Z ≤
      (tapped d p a c).read Z ⊔ leaves267 d p a c Z t) :
    |pieceNet228 d p sys pr l t a c - t * chargeWidth228 d p pr l D₀ a c| ≤
      max ε (t*δ) := by
  have hlo := lower266 d p a c sys pr l q code f hf hq D₀ ε hsize hs ht.2
  have hhi := upper267 d p a c sys pr l D₀ δ ht hV he
  rw [abs_le]
  exact ⟨by linarith only [hlo,le_max_left ε (t*δ)],
    by linarith only [hhi,le_max_right ε (t*δ)]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.isolated267
