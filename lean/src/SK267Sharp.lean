import SK267Vector
import SK267End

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
theorem leafBill267 {t : ℝ} (ht : t ∈ Set.Icc 0 ((G:ℝ)^250))
    (hV : ∀ Z : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 t a c).read Z ≤
      (tapped d p a c).read Z ⊔ leaves267 d p a c Z t) :
    sys.C.cost (piece228 d p pr l t a c) ≤ sys.C.cost (tapped d p a c) +
      ((batch G:ℝ) * allLength267 d p a c * ((G:ℝ)^300 - t) +
        (batch G:ℝ) * p.out.mass * Module.finrank ℚ E *
          Real.log (modulus pr l) * ((G:ℝ)^250-t) +
        vectorCost267 d p a c * t) := by
  have htop : t ≤ (G:ℝ)^300 := by
    rcases G.eq_zero_or_pos with h|h
    · simpa only [h,Nat.cast_zero,zero_pow (by decide : 250 ≠ 0),zero_pow (by decide : 300 ≠ 0)]
        using ht.2
    · exact ht.2.trans (pow_le_pow_right₀
        (by exact_mod_cast Nat.succ_le_of_lt h : 1 ≤ (G:ℝ)) (by decide))
  apply sys.C_transfer.cost_le_of_ub
  intro Z
  rw [piece228,piecePrior228, Test.read_add,Test.read_add,Test.read_add]
  exact join267 _ _ _ _ _ (markers267 d p a c Z htop)
    (prefix267 d p a c Z (modulusPositive pr l).ne' ht.2)
    (hV Z) (vector267 d p a c Z ht.1)


variable {Q : Type} [AddCommGroup Q] [Finite Q]
    (q : (Fin (batch G) → 𝓞 E) → Q) (code : Q → 𝓞 E)
    (f : Q →+ (Fin (batch G) → ModO E (modulus pr l)))

theorem sharp267 (hf : Function.Surjective f)
    (hq : ∀ x b, f (q x) b = modO (modulus pr l) (x b))
    (D₀ ε δ : ℝ)
    (hsize : Real.log (Nat.card Q) =
      (batch G:ℝ) * Module.finrank ℚ E * residual267 d p a c D₀)
    (hs : sys.C.cost (tapped d p a c) +
        (capWindows d p p.κ₀ p.pos (now d p c) + capWindows d p 1 one_pos (p.old a)) * batch G +
        p.out.mass * (G:ℝ)^250 * Real.log (Nat.card Q) -
        (batch G:ℝ) * p.out.mass * ε ≤ sys.C.cost (paid266 d p a c q code))
    (he : vectorCost267 d p a c ≤ (batch G:ℝ) * (allLength267 d p a c +
      p.out.mass * (Module.finrank ℚ E * residual267 d p a c D₀ + δ)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 ((G:ℝ)^250))
    (hV : ∀ Z : ScaledModel sys.v₀ 0, (pieceTap228 d p 0 t a c).read Z ≤
      (tapped d p a c).read Z ⊔ leaves267 d p a c Z t) :
    |pieceNet228 d p sys pr l t a c - t * chargeWidth228 d p pr l D₀ a c| ≤
      max ε (t*δ) := by
  have hlo := lower266 d p a c sys pr l q code f hf hq D₀ ε hsize hs ht.2
  have hhi : pieceNet228 d p sys pr l t a c ≤ t * chargeWidth228 d p pr l D₀ a c + t * δ := by
    have h := leafBill267 d p a c sys pr l ht hV
    rw [pieceNet228,bill228,div_le_iff₀ (mul_pos (batch_pos G) p.out.mass_pos),
      localCap228,cap267,cap267]
    change _ ≤ (t * ((Module.finrank ℚ E:ℝ) * (residual267 d p a c D₀ -
        Real.log (modulus pr l))) + t * δ) * _
    have h' := mul_le_mul_of_nonneg_right he ht.1
    unfold allLength267 at h h'
    linarith only [h,h']
  rw [abs_le]
  exact ⟨by linarith only [hlo,le_max_left ε (t*δ)],
    by linarith only [hhi,le_max_right ε (t*δ)]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafBill267
#print axioms Erdos366.Skeleton.Neutral.sharp267
