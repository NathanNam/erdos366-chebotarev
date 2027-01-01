import SK254End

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


open PowerPrice Erdos366.Prices.Cut
variable {K X J I : Type} [Field K] {A : Env X}
  (P : WindowPrice.Mux K A J (Fin 2 × I) 1)
local notation "ν[" r "]" => Var (P.Assign r) P.Term

/-- A zero marker shift leaves the nonnegative clipped power charge
unchanged, including the zero charge at the first index. -/
theorem guards280 (T r α ε κ M : ℝ) (s : ν[r] → ℝ)
    (hr : 0 < r) (hε : 0 ≤ ε) (hm : ∀ i k, s (.inr (i,k)) = 0) :
    let w := pad (sensorW210 P T r α ε) +
      fun o : Option ν[r] => (κ/r) * o.elim (-M) s
    ∀ i k, 0 ≤ w (some (.inr (i,k))) := by
  intro w i k
  change 0 ≤ charges P.weight α r ε i k.val + (κ/r) * s (.inr (i,k))
  rw [hm,mul_zero,add_zero,← charges_zero P.weight α r ε i]
  exact charges_mono P.weight α hr hε i (Nat.zero_le _)

/-- The signal coordinates retain their original score plus the
specified shift in its numerator. -/
theorem signal280 (T r α ε κ M : ℝ) (s : ν[r] → ℝ) :
    let w := pad (sensorW210 P T r α ε) +
      fun o : Option ν[r] => (κ/r) * o.elim (-M) s
    ∀ i k, w (some (.inl ⟨i,k⟩)) =
      (P.score 1 T 0 0 i k + κ * s (.inl ⟨i,k⟩))/r := by
  intro w i k
  change P.score 1 T 0 0 i k / r + (κ/r) * s (.inl ⟨i,k⟩) = _
  rw [div_mul_eq_mul_div,add_div]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.guards280
#print axioms Erdos366.Skeleton.Neutral.signal280
