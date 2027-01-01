import SK267Bill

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
def residual267 (D₀ : ℝ) : ℝ :=
  Sum.elim (fun _ => p.width a)
    (Sum.elim (fun _ => p.width a) (fun _ => p.width a - D₀)) c

theorem upper267 (D₀ δ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 ((G:ℝ)^250))
    (hV : ∀ Z : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 t a c).read Z ≤
      (tapped d p a c).read Z ⊔ leaves267 d p a c Z t)
    (he : entropy267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
      p.out.mass * (Module.finrank ℚ E * residual267 d p a c D₀ + δ))) :
    pieceNet228 d p sys pr l t a c ≤ t * chargeWidth228 d p pr l D₀ a c + t * δ := by
  have h := bill267 d p a c sys pr l ht hV
  rw [pieceNet228,bill228,div_le_iff₀ (mul_pos (batch_pos G) p.out.mass_pos),
    localCap228,cap267,cap267]
  change _ ≤ (t * ((Module.finrank ℚ E:ℝ) * (residual267 d p a c D₀ -
      Real.log (modulus pr l))) + t * δ) * _
  have h' := mul_le_mul_of_nonneg_right he ht.1
  unfold allLength267 at h h'
  linarith only [h,h']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residual267
#print axioms Erdos366.Skeleton.Neutral.upper267
