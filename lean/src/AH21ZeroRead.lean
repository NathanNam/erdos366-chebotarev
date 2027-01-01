import Q18PathVolume

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
open Erdos366.Flag
open scoped Classical

variable {p : Nat.Primes} {E : Type} [Field E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
local notation "ι₊" => {i // 0 < q i}
local notation "ιv" => (Subtype.val : ι₊ → ι)

theorem positive_free (b : ι → Fin m → E) (hb : Independent τ b) :
    Independent (τ ∘ ιv) (b ∘ ιv) := by
  intro i
  let f : {j : ι₊ // (τ ∘ ιv) j = (τ ∘ ιv) i} → {j // τ j = τ i.val} :=
    fun j => ⟨j.val.val,j.property⟩
  refine (hb i.val).comp f ?_
  intro x y h
  have hxy := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext hxy)

variable [NumberField E] [IsGalois ℚ E] (F : Coordinates p E m) (u : Fin m → Tilt p)
    (a : ι → Fin m → (prism p).R E)

/-- Every prefix bounded by q has exactly the same readings at retained labels.
The omitted labels impose only divisibility by one. -/
theorem positive_readings (k : ι → ℕ) (hk : k ≤ q) (i : ι₊) :
    readings (parameter (τ ∘ ιv)) (direction (τ ∘ ιv)) (corrected (a ∘ ιv) F u)
      (k ∘ ιv) i = readings (parameter τ) (direction τ) (corrected a F u) k i.val := by
  have hz (x : Col ((prism p).R E) m) :
      requests (parameter (τ ∘ ιv)) (corrected (a ∘ ιv) F u) (k ∘ ιv) x = 0 ↔
      requests (parameter τ) (corrected a F u) k x = 0 := by
    rw [req_zero,req_zero]
    constructor
    · intro h j
      by_cases hj : 0 < q j
      · exact h ⟨j,hj⟩
      · have h0 : k j = 0 := Nat.eq_zero_of_le_zero ((hk j).trans (Nat.le_of_not_lt hj))
        rw [h0,pow_zero]
        exact one_dvd _
    · exact fun h j => h j.val
  ext y
  constructor
  · rintro ⟨x,z,h,hz',hy⟩
    exact ⟨x,z,(hz x).mp h,hz',hy⟩
  · rintro ⟨x,z,h,hz',hy⟩
    exact ⟨x,z,(hz x).mpr h,hz',hy⟩

end
end Erdos366.GraphLift
