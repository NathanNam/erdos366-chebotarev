import SK147End

/-! The finite graph sum uses the very same local terms and place weights
as the global quotient-length sum. Support controls omitted primes. -/
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

theorem leftBridge (hs : support d b) :
    graphLeft d b = ∑' p, d.lengthPrime b.Y p := by
  symm
  change (∑' p, d.lengthPrime b.Y p) = ∑ p ∈ b.pr, d.lengthPrime b.Y p
  apply tsum_eq_sum
  intro p hp
  unfold Presentation.lengthPrime
  apply Finset.sum_eq_zero
  intro v _
  obtain ⟨_,hv,hk,_⟩ := hs.2 p hp v
  rw [hv,Finset.sum_eq_zero (fun k _ => hk k),add_zero,mul_zero]

end
end Erdos366.Skeleton.Neutral
