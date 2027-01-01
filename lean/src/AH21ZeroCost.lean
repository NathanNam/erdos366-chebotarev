import AH21ZeroLength
import R18Signed

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
open Erdos366.Flag
open scoped Classical

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} [Fintype ι] {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (F : Coordinates p E m) (b : ι → Fin m → E)
local notation "ι₊" => {i // 0 < q i}
local notation "ιv" => (Subtype.val : ι₊ → ι)

theorem positive_sum (f : ι → ℝ) (h : ∀ i, q i = 0 → f i = 0) :
    ∑ i : ι₊, f i.val = ∑ i, f i := by
  refine Fintype.sum_of_injective ιv Subtype.val_injective (f ∘ ιv) f ?_ (fun _ => rfl)
  intro j hj
  apply h j
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun hq => hj ⟨⟨j,hq⟩,rfl⟩))

/-- Restrict one clearing to positive orders. This keeps both the colength
and the correction for denominators, independently of the standard choices. -/
theorem volume_positive (hb : Independent τ b) (u : Fin m → Tilt p) (hu : ∀ j, u j ≠ 0) :
    volume τ q F u b = volume (τ ∘ ιv) (q ∘ ιv) F u (b ∘ ιv) := by
  let B := standard p b
  let C : Clearing p (b ∘ ιv) :=
    ⟨B.scale ∘ ιv,fun j => B.ne j.val,B.lift ∘ ιv,fun j => B.rep j.val⟩
  have hr := positive_free τ q b hb
  have he : adjusted (τ ∘ ιv) (q ∘ ιv) F u C = adjusted τ q F u B := by
    unfold adjusted
    refine congrArg₂ (· - ·) (positive_colength τ q F u B.lift
      (cleared_pivots τ F u hu hb B) (cleared_pivots (τ ∘ ιv) F u hu hr C)) ?_
    exact positive_sum q (fun i => Erdos366.Flag.charge τ q i (B.scale i)) fun i hi => by simp [Erdos366.Flag.charge,hi]
  exact (adjusted_eq (τ ∘ ιv) (q ∘ ιv) F u hu (b ∘ ιv) hr C
    (standard p (b ∘ ιv)) |>.trans he).symm

/-- Delete every order-zero label at once, for arbitrary real shifts. -/
theorem signed_positive (hb : Independent τ b) (d : Fin m → ℝ) :
    signedCost τ q F b d = signedCost (τ ∘ ιv) (q ∘ ιv) F (b ∘ ιv) d := by
  have hc : rawCost τ q F b = rawCost (τ ∘ ιv) (q ∘ ιv) F (b ∘ ιv) := by
    funext u
    exact volume_positive τ q F b hb (fun i => (u i).val) fun i => (u i).property
  have ho : orderSum (q ∘ ιv) = orderSum q :=
    positive_sum q (fun i => (q i : ℝ)) fun i hi => by simp [hi]
  rw [signedCost,signedCost,hc,ho]

end
end Erdos366.GraphLift
