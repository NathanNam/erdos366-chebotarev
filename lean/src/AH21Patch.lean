import Q18Merge

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer
variable {p : Nat.Primes} {E ι : Type} [Field E] {n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (b c : ι → Fin n → E)

/-- Replace all rows at precisely the selected slots. -/
def patch (S : Finset (Layer.Slot p E)) (i : ι) := if τ i ∈ S then c i else b i

variable (S : Finset (Layer.Slot p E)) (t : Layer.Slot p E)

theorem patch_in (ht : t ∈ S) :
    rowsAt τ t (patch τ b c S) = rowsAt τ t c := by
  funext i
  exact ite_eq_left (show τ i.val ∈ S by rw [i.property]; exact ht)

theorem patch_out (ht : t ∉ S) :
    rowsAt τ t (patch τ b c S) = rowsAt τ t b := by
  funext i
  exact ite_eq_right (show τ i.val ∉ S by rw [i.property]; exact ht)

theorem patch_independent (hb : Independent τ b) (hc : Independent τ c) :
    Independent τ (patch τ b c S) := by
  intro i
  change LinearIndependent E (rowsAt τ (τ i) (patch τ b c S))
  by_cases h : τ i ∈ S
  · rw [patch_in τ b c S _ h]
    exact hc i
  · rw [patch_out τ b c S _ h]
    exact hb i

theorem patch_off : off τ t (patch τ b c S) (patch τ b c (insert t S)) := by
  intro i hi
  simp [patch,hi]

variable [Fintype ι]

def occupied := Finset.univ.image τ

theorem patch_all : patch τ b c (occupied τ) = c := by
  funext i
  exact ite_eq_left (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end
end Erdos366.GraphLift
