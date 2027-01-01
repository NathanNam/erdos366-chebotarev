import AH21Label

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.BlockFlag Erdos366.Cells Erdos366.Primary
open Global366 OAI.NumberTheory.Beal.Jets NumberField
open Set MeasureTheory
variable {p : Nat.Primes} {E β γ : Type} [Field E] {m k r : ℕ}
  {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin m) (D : Fin m → Fin k → 𝓞 E)
  (i : Cell A false γ)
variable (color : ℝ → γ) (s : ℤ) (v : Fontaine.Branch p E) (x : ℝ)

variable [Fintype β]

def visits (y : Cell A false γ × ℤ) : Prop :=
  (y.2,v) ∈ occupied (location g q y.1) ∧ x ∈ sourceBand p (piece color y.1) y.2

theorem supported {y : Cell A false γ × ℤ} (h : visits g q color v x y) :
    Nonempty (Original A g q x v) := by
  obtain ⟨hz,hx⟩ := h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz
  exact ⟨slot_labels g q y.1 color y.2 v x hx ⟨j,hj⟩⟩

/-- Each occupied original slot is counted once, even when several labels
on that slot are present or the partition has empty pieces. -/
theorem once_per_slot :
    Nonempty (Original A g q x v) ↔ ∃! y : Cell A false γ × ℤ, visits g q color v x y := by
  constructor
  · rintro ⟨⟨j,ha,hg,hq⟩⟩
    obtain ⟨⟨i,z⟩,hj,hz⟩ := occurrence_exists (A := A) color false ha
    change z.val.2 = j at hj
    subst j
    refine ⟨(i,z.val.1),⟨Finset.mem_image.mpr ⟨⟨z,hq⟩,Finset.mem_univ _,Prod.ext rfl hg⟩,hz⟩,?_⟩
    rintro ⟨j,l⟩ ⟨_,u,hu,he⟩
    obtain ⟨w,hw,hf⟩ := hz
    obtain ⟨hs,rfl⟩ := unique_coordinates hu.1.1 hw.1.1 (he.trans hf.symm)
    exact Prod.ext (cell_ext (hu.1.2.symm.trans hw.1.2) (hu.2.symm.trans hw.2)) hs
  · rintro ⟨y,hy,_⟩
    exact supported g q color v x hy

end
end Erdos366.GraphLift
