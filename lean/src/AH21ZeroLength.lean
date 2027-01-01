import AH21ZeroRead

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
    (F : Coordinates p E m) (u : Fin m → Tilt p)
    (a : ι → Fin m → (prism p).R E)
local notation "ι₊" => {i // 0 < q i}
local notation "ιv" => (Subtype.val : ι₊ → ι)

/-- Compare the pivot contributions along the path to q. A step that still
lies below q must increment one of the retained indices. -/
theorem positive_colength (hp : Pivots τ (corrected a F u))
    (hr : Pivots (τ ∘ ιv) (corrected (a ∘ ιv) F u)) :
    colength (τ ∘ ιv) (corrected (a ∘ ιv) F u) (q ∘ ιv) =
      colength τ (corrected a F u) q := by
  let L := corrected a F u
  let M := corrected (a ∘ ιv) F u
  refine counts_induct (fun k => k ≤ q →
    colength (τ ∘ ιv) M (k ∘ ιv) = colength τ L k) ?_ ?_ q le_rfl
  · intro _
    change colength (τ ∘ ιv) M 0 = colength τ L 0
    rw [colength,colength,measured _ _ _ _ (initial _ _),measured _ _ _ _ (initial _ _)]
  intro k j ih hk
  have hj : 0 < q j := by
    have h := hk j
    simp only [bump,ite_true] at h
    omega
  let i : ι₊ := ⟨j,hj⟩
  have hl : k ≤ q := fun t => le_trans (Nat.le_add_right _ _) (hk t)
  have he : bump k j ∘ ιv = bump (k ∘ ιv) i := by
    funext t
    simp only [bump,Function.comp_apply,← Subtype.val_inj]
    rfl
  obtain ⟨z,hz,h⟩ := hp.principal k j
  have hh : ∀ y, y ∈ readings (parameter (τ ∘ ιv)) (direction (τ ∘ ιv)) M
      (k ∘ ιv) i ↔ z ∣ y := by
    rw [positive_readings τ q F u a k hl]
    exact h
  rw [he,hr.contribution _ _ _ hz hh,hp.contribution _ _ _ hz h,ih hl]
  rfl

end
end Erdos366.GraphLift
