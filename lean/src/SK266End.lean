import SK266Lift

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

include f in
/-- The whole lower inequality in the packet estimate from a single
full-quotient saturation estimate at the ceiling. -/
theorem lower266 (hf : Function.Surjective f)
    (hq : ∀ x b, f (q x) b = modO (modulus pr l) (x b))
    (D₀ ε : ℝ)
    (hsize : Real.log (Nat.card Q) =
      (batch G:ℝ) * Module.finrank ℚ E *
        (Sum.elim (fun _ => p.width a)
          (Sum.elim (fun _ => p.width a) (fun _ => p.width a - D₀)) c))
    (hs : sys.C.cost (tapped d p a c) +
        (capWindows d p p.κ₀ p.pos (now d p c) + capWindows d p 1 one_pos (p.old a)) * batch G +
        p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
        (batch G:ℝ) * p.out.mass * ε ≤ sys.C.cost (paid266 d p a c q code))
    {t : ℝ} (ht : t ≤ (G:ℝ)^250) :
    t * chargeWidth228 d p pr l D₀ a c - ε ≤ pieceNet228 d p sys pr l t a c := by
  have h := hs.trans (lift266 d p a c sys pr l q code f hf hq ht)
  rw [pieceNet228,bill228,le_div_iff₀ (mul_pos (batch_pos G) p.out.mass_pos)]
  rw [hsize] at h
  unfold chargeWidth228 localCap228
  linarith only [h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower266
