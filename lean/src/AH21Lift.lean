import AH21Graph
import AH21Map
import AH21Section

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.BlockFlag
variable {E ι : Type} [Field E] {m k r : ℕ} (π : Layout m k r)
  (q : ι → ℕ) (x : ι → Fin m → E) (b c : ι → Fin k → E)

/-- The earlier coordinates must undergo the same change as the outer rows. -/
def Applies (z : ι → Fin m → E) : Prop :=
  ∃ T : (Fin k → E) →ₗ[E] (Fin m → E), (∀ i, T (b i) = x i) ∧ ∀ i, T (c i) = z i

theorem unique_earlier (h : Moves E q b c) :
    ∃! z, Applies x b c z := by
  obtain ⟨T,ht⟩ := prescribe b x h.1
  refine ⟨T ∘ c,⟨T,ht,fun _ => rfl⟩,?_⟩
  rintro z ⟨R,hr,hz⟩
  funext i
  rw [← hz]
  exact prescribed_unique b x q c h R T hr ht i

variable [Fintype ι] (z : ι → Fin m → E)

theorem lifted_levels (h : Moves E q b c) (a : Applies x b c z) :
    Moves E q (together π x b) (together π z c) ∧
    ∀ l, Flag.change E q l (together π x b) (together π z c) = Flag.change E q l b c := by
  obtain ⟨T,ht,ht'⟩ := a
  rw [← graph_eq π x b T ht,← graph_eq π z c T ht']
  exact ⟨image_moves _ q b c (graph_injective π T) h,
    image_change _ q b c (graph_injective π T) h⟩

variable [DecidableEq ι]

theorem lifted_product (h : Moves E q b c) (a : Applies x b c z) :
    multDet E q (together π x b) (together π z c) = multDet E q b c := by
  obtain ⟨T,ht,ht'⟩ := a
  rw [← graph_eq π x b T ht,← graph_eq π z c T ht']
  exact image_product _ q b c (graph_injective π T) h

end
end Erdos366.GraphLift
