import DD12Schedule

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
open scoped Classical
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits
variable {β E : Type} [Field E] [NumberField E] {G k e : ℕ}

variable (B : Board β E G k e) (s : Fin (k+1)) (a : Fin G)

variable (j : Fin (G^2)) (t : Fin (lengthOf B) → ℝ)
    {x : Fin (lengthOf B) → Fin (k+1) → ℝ}
    (p : ℕ) (q : Block B s → ℕ)

theorem indexed_singles (hl : 1 ≤ log G)
    (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8)
    (supply : ∀ b, Near B s b (q b)) (b : Block B s) :
    Singles G (top k (log G))
      (fun τ => prime B s p q (index B s (some (b,τ))))
      (fun τ => translated B s a j t (index B s (some (b,τ)))) := by
  simp only [prime_one,translated,addition_one,List.map_cons,List.map_nil]
  exact singles B s a t hl big b (supply b)

theorem indexed_closing (place : Placed G B.J B.P B.R e x t)
    (eq : B.R (some s) = log p) (hp : p.Prime) (sp : Split E p)
    (v : Nonempty (PPlace E p)) :
    Closing G (top k (log G)) (prime B s p q (index B s none))
      (translated B s a j t (index B s none)) := by
  rw [prime_last,translated,addition_last]
  exact (place.2.2 a j s (fun _ => marker G) (fun _ => height_ok G) p eq hp sp v).1

/-- This is the factor input for the full level, in the application's
step order. No multiplier or step grouping has to be supplied. -/
theorem level_factors [IsGalois ℚ E] (place : Placed G B.J B.P B.R e x t)
    (hl : 1 ≤ log G) (big : B.C + 2 + Erdos366.RunFactors.budget E ≤ (log G)^8)
    (eq : B.R (some s) = log p) (hp : p.Prime) (sp : Split E p)
    (v : Nonempty (PPlace E p)) (supply : ∀ b, Near B s b (q b)) :
    ∃ m : Steps B s → β → Erdos366.DigitPrice.Multiplier E,
      (∀ d, Slot G (top k (log G)) (prime B s p q d) (translated B s a j t d) (m d)) ∧
      ∀ i, ∃ z : ℤ, z ≠ 0 ∧ ∏ d, ((m d i).value : E) = (z:E) :=
  Erdos366.RunFactors.multipliers (ps:=prime B s p q) (R:=translated B s a j t)
    (index B s) (indexed_closing B s a j t p q place eq hp sp v)
    (indexed_singles B s a j t p q hl big supply)

theorem outside {S : Set ℕ} (hp : p ∉ S) (hq : ∀ b, q b ∉ S) (d : Steps B s) :
    prime B s p q d ∉ S := by
  obtain ⟨u,rfl⟩ := (index B s).surjective d
  cases u with
  | none => rw [prime_last]; exact hp
  | some v => rw [prime_one]; exact hq _

end
end Erdos366.SingleRuns
