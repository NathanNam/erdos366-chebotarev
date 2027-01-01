import DB12Placement

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}

variable {x y : Fin H → ℝ} {T u v : ℝ} {B : List (Raw H β E)}

theorem joins_congr (h : Joins x T B u v)
    (agree : ∀ b ∈ B, y b.1 = x b.1) : Joins y T B u v := by
  induction B generalizing u with
  | nil => exact h
  | cons b bs ih =>
    rw [Joins,agree b List.mem_cons_self]
    exact ⟨h.1,ih h.2 (fun r hr => agree r (List.mem_cons_of_mem b hr))⟩

theorem tiles_congr (h : Tiles x T B)
    (agree : ∀ b ∈ B, y b.1 = x b.1) : Tiles y T B := by
  intro l g
  obtain ⟨u,L,perm,joins⟩ := h l g
  refine ⟨u,L,perm,joins_congr joins ?_⟩
  intro r hr
  exact agree r (List.mem_filter.mp (perm.mem_iff.mp hr)).1

end
end Erdos366.GroupOrder
